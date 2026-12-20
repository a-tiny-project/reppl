import argparse
from email.utils import formatdate, parsedate_to_datetime
import gzip
import hashlib
from html import escape
from concurrent.futures import ThreadPoolExecutor
import http.client
import http.server
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tarfile
import tempfile
import threading
import time
import urllib.error
import urllib.parse
import urllib.request

PART = 64 << 20
SITE = "reppl-site.tar.gz"
LISTING = "FILES.sha256"
PREPRINT = "reppl-lafi-preprint.pdf"
ASSETS = [SITE, PREPRINT]
CHIC = "https://a-tiny-project.github.io/chic/?route=/notebook"
SOURCE = "https://github.com/a-tiny-project/reppl"
SITE_FILES = {
    "index.html", "assets/logo.svg",
    *(f"assets/figures/{n:02d}.svg" for n in range(1, 44)),
    "assets/article.css", "assets/article.js", "assets/reppl.css", "assets/reppl.js",
    "assets/fonts/source-serif.woff2", "assets/fonts/source-serif-italic.woff2",
    "assets/fonts/source-sans.woff2", "assets/fonts/source-serif.LICENSE.txt",
    "assets/fonts/source-sans.LICENSE.txt",
}
ACTIONS = {
    "checkout": "actions/checkout@d23441a48e516b6c34aea4fa41551a30e30af803",
    "configure": "actions/configure-pages@983d7736d9b0ae728b81ab479565c72886d7745b",
    "upload": "actions/upload-pages-artifact@7b1f4a764d45c48632c6b24a0339c27f5614fb0b",
    "deploy": "actions/deploy-pages@d6db90164ac5ed86f2b6aed7e0febac5b3c0c03e",
}

WORKFLOW = """name: Deploy the qualified RePPL site
on:
  push:
    branches: [{branch}]
permissions:
  contents: read
concurrency:
  group: pages
  cancel-in-progress: false
jobs:
  deploy:
    runs-on: ubuntu-latest
    permissions:
      contents: read
      pages: write
      id-token: write
    environment:
      name: github-pages
      url: ${{{{ steps.deployment.outputs.page_url }}}}
    steps:
      - uses: {checkout}
        with:
          persist-credentials: false
      - uses: {configure}
      - name: Assemble and check the project page
        run: python3 pages.py assemble --assets payload --record deployment.json --output reppl-site
      - uses: {upload}
        with:
          path: reppl-site
      - id: deployment
        uses: {deploy}
"""


TYPES = {
    ".css": ("text/css; charset=utf-8", True),
    ".csv": ("text/csv; charset=utf-8", True),
    ".gz": ("application/gzip", False),
    ".html": ("text/html; charset=utf-8", True),
    ".jpg": ("image/jpeg", False),
    ".js": ("application/javascript; charset=utf-8", True),
    ".json": ("application/json; charset=utf-8", True),
    ".lua": ("text/x-lua", False),
    ".map": ("application/json; charset=utf-8", True),
    ".md": ("text/markdown; charset=utf-8", True),
    ".mjs": ("text/javascript; charset=utf-8", True),
    ".pdf": ("application/pdf", False),
    ".png": ("image/png", False),
    ".svg": ("image/svg+xml", True),
    ".ts": ("video/mp2t", False),
    ".ttf": ("font/ttf", True),
    ".txt": ("text/plain; charset=utf-8", True),
    ".wasm": ("application/wasm", True),
    ".woff": ("font/woff", False),
    ".woff2": ("font/woff2", False),
}
UNTYPED = ("application/octet-stream", True)
SMALLEST_GZIPPED = 256
COMPARED = ["content-type", "content-encoding", "cache-control", "vary", "accept-ranges", "access-control-allow-origin", "content-length"]


IMPORT = re.compile(
    r"""(?:\bimport\s*(?:[\w*{}\s,$]+\s*from\s*)?|\bexport\s*(?:\*|\{[^}]*\})\s*from\s*|\bimport\s*\(\s*)["'](\.{1,2}/[^"'\s]+)["']"""
)


def unresolved_imports(site):
    missing = []
    for file in sorted([*site.rglob("*.js"), *site.rglob("*.mjs")]):
        for target in IMPORT.findall(file.read_text(errors="replace")):
            if not (file.parent / re.split(r"[?#]", target)[0]).resolve().is_file():
                missing.append(f"{file.relative_to(site)} imports {target}")
    return missing


def digest(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def fetch(url, headers=None):
    request = urllib.request.Request(url, headers={"User-Agent": "reppl-pages", **(headers or {})})
    with urllib.request.urlopen(request) as response:
        return response.status, response.headers.get_content_type(), response.read()


def listed(text, label=LISTING):
    entries = []
    seen = set()
    for line in text.splitlines():
        sha, separator, name = line.partition("  ")
        path = Path(name)
        if not separator or not re.fullmatch(r"[0-9a-f]{64}", sha) or path.is_absolute() or ".." in path.parts or not name:
            raise SystemExit(f"pages: {label} has a line that names no file under the site: {line!r}")
        if name in seen:
            raise SystemExit(f"pages: {label} lists {name} twice")
        seen.add(name)
        entries.append((sha, name))
    return entries


def mirror(args):
    base = args.url.rstrip("/") + "/"
    text = fetch(base + "downloads/" + LISTING)[2].decode()
    entries = listed(text)
    output = args.output

    def one(entry):
        sha, name = entry
        target = output / name
        if target.is_file() and digest(target) == sha:
            return None
        try:
            body = fetch(base + urllib.parse.quote(name))[2]
        except urllib.error.HTTPError as error:
            return f"{name}: the site answered {error.code}"
        if hashlib.sha256(body).hexdigest() != sha:
            return f"{name}: the site served {len(body)} bytes whose SHA-256 is not {sha}"
        target.parent.mkdir(parents=True, exist_ok=True)
        partial = target.with_name(target.name + ".partial")
        partial.write_bytes(body)
        partial.replace(target)
        return None

    with ThreadPoolExecutor(8) as pool:
        failures = [failure for failure in pool.map(one, entries) if failure]
    if failures:
        raise SystemExit(f"pages: {output} is not a copy of {base}; these files did not match {LISTING}\n" + "\n".join(failures))
    (output / "downloads").mkdir(parents=True, exist_ok=True)
    (output / "downloads" / LISTING).write_text(text)
    print(f"pages: {output} holds the {len(entries)} files {base} lists, each matching its SHA-256")


def asset_table(assets):
    table = {}
    for name in ASSETS:
        path = assets / name
        if not path.is_file() or path.is_symlink():
            raise SystemExit(f"pages: missing regular file {name}")
        table[name] = {"size": path.stat().st_size, "sha256": digest(path)}
    return table


def archived(archive, name):
    entry = archive.getmember(name)
    if not entry.isfile():
        raise SystemExit(f"pages: {name} is not a file")
    return archive.extractfile(entry).read()


def deployment(table, revision, date, read):
    build = json.loads(read("BUILD.json"))
    if revision is None:
        revision = build.get("revision")
    if not isinstance(revision, str) or not re.fullmatch(r"[0-9a-f]{40}", revision) or revision == "0" * 40:
        raise SystemExit("pages: missing source revision")
    if build.get("dirty") is not False or build.get("revision") != revision:
        raise SystemExit(f"pages: the page was not built from clean revision {revision}")
    files = build.get("files")
    if not isinstance(files, dict) or files.keys() != SITE_FILES:
        raise SystemExit("pages: unexpected or missing files in BUILD.json")
    for name in sorted(SITE_FILES):
        body = read(name)
        if not body or hashlib.sha256(body).hexdigest() != files[name]:
            raise SystemExit(f"pages: {name} differs from BUILD.json")
        if name.endswith(".woff2") and not body.startswith(b"wOF2"):
            raise SystemExit(f"pages: {name} is not a WOFF2 font")
        if name == "index.html":
            for url in [CHIC, SOURCE]:
                if f'href="{url}"'.encode() not in body:
                    raise SystemExit(f"pages: the project page has no link to {url}")
    return {
        "kind": "RePPL site publication",
        "date": date,
        "source_revision": revision,
        "assets": table,
        "files": files,
    }


def release_identity(args, table):
    if not re.fullmatch(r"v[0-9]{2}\.[0-9]{1,2}\.[0-9]+", args.release):
        raise SystemExit("pages: expected a release tag such as v26.10.4")
    prefix = "reppl-" + args.release
    source = prefix + ".tar.gz"
    sums = {name: sha for sha, name in listed((args.assets / "SHA256SUMS").read_text(), "SHA256SUMS")}
    if set(sums) != {source, *ASSETS}:
        raise SystemExit("pages: SHA256SUMS must list the source, site and preprint")
    for name, sha in sums.items():
        actual = digest(args.assets / source) if name == source else table[name]["sha256"]
        if actual != sha:
            raise SystemExit(f"pages: {name} differs from SHA256SUMS")
    with tarfile.open(args.assets / source) as archive:
        raw = archived(archive, f"{prefix}/release.json")
    if args.manifest and raw != args.manifest.read_bytes():
        raise SystemExit("pages: the source manifest differs from the release tag")
    release = json.loads(raw)
    if release["name"] != "reppl" or release["version"] != args.release:
        raise SystemExit("pages: the source manifest names a different release")
    expected = sorted((name, table[name]["sha256"]) for name in ASSETS)
    if sorted((item["name"], item["sha256"]) for item in release["downloads"]) != expected:
        raise SystemExit("pages: the downloads differ from the source manifest")
    return {"tag": args.release, "archive": source, "sha256": sums[source]}


def assemble(args):
    assets = args.assets
    if args.record:
        parts = sorted(assets.glob(SITE + ".part-*"))
        if parts:
            with (assets / SITE).open("wb") as output:
                for part in parts:
                    with part.open("rb") as fragment:
                        shutil.copyfileobj(fragment, output)
    table = asset_table(assets)
    if args.record:
        expected = json.loads(args.record.read_text())
        if table != expected["assets"]:
            raise SystemExit(f"pages: the downloads differ from {args.record}")
        revision, date = expected["source_revision"], expected["date"]
    else:
        release = release_identity(args, table)
        revision, date = None, args.date
    sums = {name: entry["sha256"] for name, entry in table.items()}
    site = args.output
    if site.exists():
        raise SystemExit(f"pages: {site} exists")
    with tarfile.open(assets / SITE) as archive:
        names = SITE_FILES | {"BUILD.json"}
        if sorted(archive.getnames()) != sorted("reppl-site/" + name for name in names):
            raise SystemExit(f"pages: {SITE} has unexpected or missing entries")
        site.mkdir(parents=True)
        for name in sorted(names):
            target = site / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(archived(archive, "reppl-site/" + name))
    missing = unresolved_imports(site)
    if missing:
        raise SystemExit("pages: modules the site imports are not in it\n" + "\n".join(missing))
    record = deployment(table, revision, date, lambda name: (site / name).read_bytes())
    if args.record:
        if record != expected:
            raise SystemExit("pages: the project page differs from the record")
    else:
        record["release"] = release
    (site / "DEPLOYMENT.json").write_text(json.dumps(record, indent=2) + "\n")
    downloads = site / "downloads"
    downloads.mkdir()
    published = ASSETS[1:]
    for name in published:
        shutil.copyfile(assets / name, downloads / name)
    shutil.copyfile(Path(__file__), downloads / "pages.py")
    sums["pages.py"] = digest(downloads / "pages.py")
    published.append("pages.py")
    (downloads / "SHA256SUMS").write_text("".join(f"{sums[name]}  {name}\n" for name in sorted(published)))
    links = "".join(f'<li><a href="{urllib.parse.quote(name)}">{escape(name)}</a></li>' for name in sorted([*published, "SHA256SUMS", LISTING]))
    date = f", published {escape(record['date'])}"
    (downloads / "index.html").write_text(
        '<!doctype html><meta charset="utf-8"><title>RePPL downloads</title>'
        f"<h1>RePPL downloads</h1><p>The LAFI preprint and site checksums{date}.</p><ul>{links}</ul>"
        f"<p>To keep a copy of the whole site, download <code>pages.py</code> and run</p>"
        '<pre>python3 pages.py mirror <span id="site">ADDRESS-OF-THIS-SITE</span> copy/reppl\npython3 pages.py serve --root copy --port 8000</pre>'
        f"<p>It fetches every file that <code>{LISTING}</code> names, checks each against its SHA-256, and refuses a copy "
        "with any file that does not match. Then open http://127.0.0.1:8000/reppl/. Running it again fetches only what changed.</p>"
        "<script>document.getElementById('site').textContent = new URL('../', location).href</script>"
        '<p><a href="../DEPLOYMENT.json">Deployment identity and checksums</a>'
        ' · <a href="../">RePPL project page</a>'
        f' · <a href="{CHIC}">Open the Kalman notebook in Chic</a></p>'
    )
    files = sorted(path.relative_to(site).as_posix() for path in site.rglob("*") if path.is_file())
    (downloads / LISTING).write_text("".join(f"{digest(site / name)}  {name}\n" for name in files))
    print(f"pages: assembled {sum(p.stat().st_size for p in site.rglob('*') if p.is_file())} bytes")


def prepare(args):
    documentation = args.documentation.resolve()
    output = args.output.resolve()
    if output.exists():
        raise SystemExit(f"pages: {output} exists")
    payload = output / "payload"
    payload.mkdir(parents=True)
    (output / ".github/workflows").mkdir(parents=True)
    with tarfile.open(documentation / SITE) as archive:
        record = deployment(asset_table(documentation), args.revision, args.date,
                            lambda name: archived(archive, "reppl-site/" + name))
    with (documentation / SITE).open("rb") as packed:
        index = 0
        while part := packed.read(PART):
            (payload / f"{SITE}.part-{index:02d}").write_bytes(part)
            index += 1
    for name in ASSETS[1:]:
        shutil.copyfile(documentation / name, payload / name)
    (output / "deployment.json").write_text(json.dumps(record, indent=2) + "\n")
    shutil.copyfile(Path(__file__), output / "pages.py")
    (output / ".github/workflows/pages-browser.yml").write_text(WORKFLOW.format(branch=args.branch, **ACTIONS))
    (output / ".gitignore").write_text(f"reppl-site/\npayload/{SITE}\n")
    print(json.dumps(record, indent=2))


def verify(args):
    base = args.url.rstrip("/") + "/"
    published = json.loads(fetch(base + "DEPLOYMENT.json")[2])
    failures = []
    if args.revision and published["source_revision"] != args.revision:
        failures.append(f"DEPLOYMENT.json names {published['source_revision']}")
    record = deployment(published["assets"], published["source_revision"], published["date"],
                        lambda name: fetch(base + name)[2])
    for key, value in record.items():
        if published.get(key) != value:
            failures.append(f"the served {key} differs from DEPLOYMENT.json")
    checksums = fetch(base + "downloads/SHA256SUMS")[2].decode()
    sums = {name: sha for sha, name in listed(checksums, "SHA256SUMS")}
    if set(sums) != {*ASSETS[1:], "pages.py"}:
        failures.append("the download checksums must name the preprint and pages.py")
    for name in [*ASSETS[1:], "pages.py"]:
        if name != "pages.py" and sums.get(name) != published["assets"][name]["sha256"]:
            failures.append(f"{name} differs from DEPLOYMENT.json")
        with urllib.request.urlopen(base + "downloads/" + name) as response:
            if hashlib.file_digest(response, "sha256").hexdigest() != sums.get(name):
                failures.append(f"{name} differs from SHA256SUMS")
    print(checksums, end="")
    if failures:
        raise SystemExit("\n".join(failures))
    print(f"pages: {base} serves {published['source_revision']} with all recorded files")


class Pages(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    root = Path(".")
    encoded = {}

    def log_message(self, *_):
        pass

    def answer(self, status, headers, body=b"", send=True):
        self.send_response(status)
        for name, value in headers.items():
            self.send_header(name, value)
        self.send_header("Content-Length", str(len(body) if send else 0))
        self.end_headers()
        if send and self.command != "HEAD":
            self.wfile.write(body)

    def do_HEAD(self):
        self.do_GET()

    def do_GET(self):
        path = urllib.parse.unquote(urllib.parse.urlsplit(self.path).path)
        file = (self.root / path.lstrip("/")).resolve()
        if not file.is_relative_to(self.root.resolve()):
            return self.answer(404, {"Content-Type": "text/html; charset=utf-8"}, b"<h1>404</h1>")
        if file.is_dir() and not path.endswith("/"):
            return self.answer(301, {"Location": path + "/", "Content-Type": "text/html; charset=utf-8"}, b"<h1>301</h1>")
        if file.is_dir():
            file = file / "index.html"
        if not file.is_file():
            return self.answer(404, {"Content-Type": "text/html; charset=utf-8", "Vary": "Accept-Encoding"}, b"<h1>404</h1>")
        stat = file.stat()
        kind, compressible = TYPES.get(file.suffix.lower(), UNTYPED)
        accepted = {token.split(";")[0].strip().lower() for token in self.headers.get("Accept-Encoding", "").split(",")}
        zipped = compressible and "gzip" in accepted and stat.st_size >= SMALLEST_GZIPPED
        tag = f'"{int(stat.st_mtime):x}-{stat.st_size:x}"'
        if zipped:
            key = (file, stat.st_mtime_ns, stat.st_size)
            if key not in self.encoded:
                self.encoded[key] = gzip.compress(file.read_bytes(), mtime=0)
            body = self.encoded[key]
            tag = "W/" + tag
        else:
            body = file.read_bytes()
        headers = {
            "Content-Type": kind,
            "Last-Modified": formatdate(int(stat.st_mtime), usegmt=True),
            "Access-Control-Allow-Origin": "*",
            "ETag": tag,
            "Expires": formatdate(time.time() + 600, usegmt=True),
            "Cache-Control": "max-age=600",
            "Accept-Ranges": "bytes",
            "Vary": "Accept-Encoding",
        }
        if zipped:
            headers["Content-Encoding"] = "gzip"
        matches = self.headers.get("If-None-Match")
        since = self.headers.get("If-Modified-Since")
        if matches and tag.removeprefix("W/") in [each.strip().removeprefix("W/") for each in matches.split(",")] or (
            not matches and since and parsedate_to_datetime(since).timestamp() >= int(stat.st_mtime)
        ):
            return self.answer(304, {"Cache-Control": headers["Cache-Control"], "ETag": tag, "Vary": "Accept-Encoding"}, send=False)
        asked = re.fullmatch(r"bytes=(\d*)-(\d*)", self.headers.get("Range", "").strip())
        if asked and asked.group(1) + asked.group(2):
            first, last = asked.groups()
            start = int(first) if first else max(len(body) - int(last), 0)
            end = min(int(last), len(body) - 1) if first and last else len(body) - 1
            if start >= len(body) or start > end:
                return self.answer(416, {**headers, "Content-Range": f"bytes */{len(body)}"}, send=False)
            headers["Content-Range"] = f"bytes {start}-{end}/{len(body)}"
            return self.answer(206, headers, body[start : end + 1])
        self.answer(200, headers, body)


def site_server(root, port=0, host="127.0.0.1"):
    handler = type("Site", (Pages,), {"root": Path(root), "encoded": {}})
    return http.server.ThreadingHTTPServer((host, port), handler)


def serve(args):
    server = site_server(args.root, args.port, args.host)
    print(f"pages: serving {args.root} as GitHub Pages does at http://{args.host}:{server.server_address[1]}/", flush=True)
    server.serve_forever()


def request(origin, path, headers):
    parts = urllib.parse.urlsplit(origin)
    connection = (http.client.HTTPSConnection if parts.scheme == "https" else http.client.HTTPConnection)(parts.netloc, timeout=60)
    connection.request("GET", path, headers={"User-Agent": "reppl-pages", **headers})
    response = connection.getresponse()
    body = response.read()
    connection.close()
    return response.status, {name.lower(): value for name, value in response.getheaders()}, body


class Unavailable(SystemExit):
    pass


def steady(origin, path, headers, tries=4):
    for attempt in range(tries):
        answer = request(origin, path, headers)
        if answer[0] < 500:
            return answer
        if attempt + 1 < tries:
            time.sleep(2 ** attempt)
    raise Unavailable(f"pages: {origin}{path} answered {answer[0]} {tries} times; the site is unavailable, which says nothing about how it answers")


def published(origin, prefix, tries=4):
    try:
        status, _, body = steady(origin, prefix + "downloads/" + LISTING, {}, tries)
    except Unavailable:
        return None
    if status != 200:
        return None
    return {prefix + line.split("  ", 1)[1] for line in body.decode().splitlines() if "  " in line}


def held(origin, prefix, paths, tries=4):
    listing = published(origin, prefix, tries)
    answers, left = {}, []
    for path in paths:
        own = path.startswith(prefix) and path != prefix
        if listing is not None and own and path not in listing:
            left.append((path, f"{LISTING} there does not name it"))
            continue
        try:
            status, headers, body = steady(origin, path, {}, tries)
        except Unavailable:
            if listing is not None or not own:
                raise
            left.append((path, f"it stays unavailable there, and the site has no {LISTING} to say it is published"))
            continue
        if status == 200:
            answers[path] = (headers, body)
    return answers, left


def validator(tag):
    found = re.fullmatch(r'(W/)?"([0-9a-f]+)-([0-9a-f]+)"', tag or "")
    return (found.group(1), int(found.group(2), 16), found.group(3)) if found else (tag, 0, None)


def different(remote, here):
    (weak, stamp, size), (local_weak, local_stamp, local_size) = validator(remote), validator(here)
    return weak != local_weak or size != local_size or abs(stamp - local_stamp) > 2


def drift(remote, here):
    if remote is None or here is None:
        return remote != here
    return abs(parsedate_to_datetime(remote).timestamp() - parsedate_to_datetime(here).timestamp()) > 2


def decoded(headers, body):
    return gzip.decompress(body) if headers.get("content-encoding") == "gzip" else body


def samples(site, prefix):
    chosen = {}
    for path in sorted(Path(site).rglob("*"), key=lambda each: (each.stat().st_size if each.is_file() else 0, str(each))):
        if path.is_file() and 16 < path.stat().st_size <= 2 << 20:
            chosen.setdefault((path.suffix.lower(), path.stat().st_size >= SMALLEST_GZIPPED), prefix + path.relative_to(site).as_posix())
    return chosen


CASES = [
    ("gzip", {"Accept-Encoding": "gzip, deflate, br"}),
    ("identity", {"Accept-Encoding": "identity"}),
    ("range", {"Accept-Encoding": "identity", "Range": "bytes=10-19"}),
    ("range gzip", {"Accept-Encoding": "gzip", "Range": "bytes=10-19"}),
    ("past the end", {"Accept-Encoding": "identity", "Range": "bytes=999999999-"}),
    ("if-none-match", {"Accept-Encoding": "gzip"}),
    ("if-modified-since", {"Accept-Encoding": "gzip"}),
]
RECORDED = COMPARED + ["etag", "last-modified", "expires", "content-range", "location"]


def exchange(server, path, name, headers, earlier, ask=request):
    condition = {"if-none-match": ("If-None-Match", "etag"), "if-modified-since": ("If-Modified-Since", "last-modified")}.get(name)
    if condition:
        first = earlier.get((path, "gzip"))
        if not first or first[0] != 200:
            return None
        headers = {**headers, condition[0]: first[1][condition[1]]}
    answer = ask(server, path, headers)
    earlier[(path, name)] = answer
    return answer


def conform(args):
    live = urllib.parse.urlsplit(args.url)
    origin = f"{live.scheme}://{live.netloc}"
    prefix = live.path.rstrip("/") + "/"
    paths = sorted(set(samples(args.site, prefix).values()) | {prefix, prefix + "index.html"})
    with tempfile.TemporaryDirectory() as temporary:
        mirror = Path(temporary)
        files = {}
        answers, left = held(origin, prefix, paths)
        for path, why in left:
            print(f"{path}: left out, {why}")
        for path, (headers, body) in answers.items():
            target = mirror / path.lstrip("/")
            if path.endswith("/"):
                target = target / "index.html"
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(body)
            stamp = parsedate_to_datetime(headers["last-modified"]).timestamp()
            os.utime(target, (stamp, stamp))
            files[path] = {"size": len(body), "last-modified": headers["last-modified"]}
        directory = next((path.rsplit("/", 2)[0] for path in files if path.count("/") > 2), None)
        cases = [(path, name, headers) for path in files for name, headers in CASES]
        cases += [(prefix + "absent-page", "absent", {})] + ([(directory, "directory", {})] if directory else [])
        recorded, failures = [], []
        remote_seen, local_seen = {}, {}
        with serving(mirror) as local:
            for path, name, headers in cases:
                remote = exchange(origin, path, name, headers, remote_seen, steady)
                if remote is None:
                    continue
                problems = compare(remote, exchange(local, path, name, headers, local_seen), name)
                failures += [f"{path} [{name}]: {problem}" for problem in problems]
                recorded.append({"path": path, "case": name, "request": headers, "status": remote[0], "headers": {key: remote[1][key] for key in RECORDED if key in remote[1]}})
                print(f"{path} [{name}]: {remote[0]} {'ok' if not problems else 'DIFFERS'}")
    if args.record:
        args.record.write_text(json.dumps({"site": args.url, "recorded": time.strftime("%Y-%m-%d", time.gmtime()), "files": files, "answers": recorded}, indent=1) + "\n")
    if failures:
        raise SystemExit("pages: the local server answers differently from the site\n" + "\n".join(failures))
    print(f"pages: the local server answers {len(recorded)} requests on {len(files)} paths as {args.url} does")


def replay(recording):
    failures = []
    with tempfile.TemporaryDirectory() as temporary:
        root = Path(temporary)
        for path, file in recording["files"].items():
            target = root / path.lstrip("/")
            if path.endswith("/"):
                target = target / "index.html"
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(bytes((index * 7919) % 251 for index in range(file["size"])))
            stamp = parsedate_to_datetime(file["last-modified"]).timestamp()
            os.utime(target, (stamp, stamp))
        seen = {}
        with serving(root) as local:
            for answer in recording["answers"]:
                here = exchange(local, answer["path"], answer["case"], answer["request"], seen)
                remote = (answer["status"], answer["headers"], None)
                failures += [f"{answer['path']} [{answer['case']}]: {problem}" for problem in compare(remote, here, answer["case"])]
    return failures


class serving:
    def __init__(self, root):
        self.server = site_server(root)

    def __enter__(self):
        threading.Thread(target=self.server.serve_forever, daemon=True).start()
        return f"http://127.0.0.1:{self.server.server_address[1]}"

    def __exit__(self, *exception):
        self.server.shutdown()
        self.server.server_close()


def compare(remote, here, name):
    (status, headers, body), (local_status, local_headers, local_body) = remote, here
    problems = [] if status == local_status else [f"status {status} here {local_status}"]
    if status in (301, 404):
        if status == 301 and urllib.parse.urlsplit(headers.get("location", "")).path != local_headers.get("location"):
            problems.append(f"location {headers.get('location')} here {local_headers.get('location')}")
        return problems
    for header in COMPARED:
        if headers.get(header) != local_headers.get(header) and not (header == "content-length" and status in (200, 304)) and not (status == 304 and header not in ("cache-control", "vary")):
            problems.append(f"{header} {headers.get(header)!r} here {local_headers.get(header)!r}")
    if different(headers.get("etag"), local_headers.get("etag")):
        problems.append(f"etag {headers.get('etag')} here {local_headers.get('etag')}")
    if status != 304 and drift(headers.get("last-modified"), local_headers.get("last-modified")):
        problems.append(f"last-modified {headers.get('last-modified')} here {local_headers.get('last-modified')}")
    for header in ["expires"]:
        if status != 304 and (header in headers) != (header in local_headers):
            problems.append(f"{header} {headers.get(header)!r} here {local_headers.get(header)!r}")

    def range_form(value):
        return re.sub(r"/\d+$", "/N", value or "") if headers.get("content-encoding") == "gzip" or status == 416 else value

    if range_form(headers.get("content-range")) != range_form(local_headers.get("content-range")):
        problems.append(f"content-range {headers.get('content-range')} here {local_headers.get('content-range')}")
    if body is None:
        return problems
    if status == 200 and decoded(headers, body) != decoded(local_headers, local_body):
        problems.append("body differs")
    if status == 206 and headers.get("content-encoding") != "gzip" and body != local_body:
        problems.append("range bytes differ")
    return problems


def main():
    parser = argparse.ArgumentParser(description="Assemble, prepare and verify the RePPL site on GitHub Pages")
    commands = parser.add_subparsers(dest="command", required=True)
    assembling = commands.add_parser("assemble", help="assemble the project page and verify its assets")
    assembling.add_argument("--assets", type=Path, required=True, help=f"directory holding {SITE} (or its parts) and the other downloads")
    identity = assembling.add_mutually_exclusive_group(required=True)
    identity.add_argument("--record", type=Path, help="deployment.json to check the assets against and publish")
    identity.add_argument("--release", help="version tag of the release whose assets to verify")
    assembling.add_argument("--manifest", type=Path, help="release.json checked out at the release tag")
    assembling.add_argument("--date", default=time.strftime("%Y-%m-%d", time.gmtime()), help="publication date of the release")
    assembling.add_argument("--output", type=Path, required=True)
    making = commands.add_parser("prepare", help="write a deployment repository for a qualified candidate")
    making.add_argument("--documentation", type=Path, required=True, help="directory with the site archive and preprint")
    making.add_argument("--revision", required=True)
    making.add_argument("--date", required=True)
    making.add_argument("--branch", required=True)
    making.add_argument("--output", type=Path, required=True)
    checking = commands.add_parser("verify", help="check a published site against DEPLOYMENT.json and the download checksums")
    checking.add_argument("url")
    checking.add_argument("--revision")
    serving = commands.add_parser("serve", help="serve an origin directory as GitHub Pages answers: types, gzip, ranges, validators")
    serving.add_argument("--root", type=Path, required=True, help="directory containing the site under its URL path")
    serving.add_argument("--host", default="127.0.0.1")
    serving.add_argument("--port", type=int, default=0)
    conforming = commands.add_parser("conform", help="check that serve answers as the published site does, path by path")
    conforming.add_argument("url", help="the published site, such as https://a-tiny-project.github.io/reppl/")
    conforming.add_argument("--site", type=Path, required=True, help="an assembled site whose paths choose one sample per file type")
    conforming.add_argument("--record", type=Path, help="write the site's answers here, dated, for the offline replay test")
    mirroring = commands.add_parser("mirror", help=f"copy a published site, every file checked against its {LISTING}")
    mirroring.add_argument("url", help="the published site, such as https://a-tiny-project.github.io/reppl/")
    mirroring.add_argument("output", type=Path, help="directory for the copy; files already there that match are kept")
    args = parser.parse_args()
    {"assemble": assemble, "prepare": prepare, "verify": verify, "serve": serve, "conform": conform, "mirror": mirror}[args.command](args)


if __name__ == "__main__":
    sys.exit(main())
