{ pkgs, toolchainFiles }:
let
  lib = pkgs.lib;
  parseVersion =
    path:
    let
      declaration = lib.removeSuffix "\n" (builtins.readFile path);
      matched = builtins.match "leanprover/lean4:v([0-9]+\\.[0-9]+\\.[0-9]+)" declaration;
    in
    if matched == null then
      throw "Lean toolchain ${toString path} must pin one stable leanprover/lean4 release"
    else
      builtins.head matched;
  versions = lib.unique (map parseVersion toolchainFiles);
  version =
    if toolchainFiles == [ ] then
      throw "no Lean toolchain files supplied"
    else if builtins.length versions != 1 then
      throw "Lean toolchains disagree: ${lib.concatStringsSep ", " versions}"
    else
      builtins.head versions;
  releases = {
    "4.34.1" = {
      x86_64-linux = {
        platform = "linux";
        hash = "sha256-R79LvXj3DC6WcFmKtxJNkrbvtzMP8z5fu0Aw9v1y5OQ=";
      };
      aarch64-linux = {
        platform = "linux_aarch64";
        hash = "sha256-/bl0ws20Yn4JDV1AB7kT4J0TxIaHIPtVlOIoCLPenjc=";
      };
      x86_64-darwin = {
        platform = "darwin";
        hash = "sha256-wv7nAlBETkbBEGonvd/vlI0eVj7vQx6qwFu5RrL3PTo=";
      };
      aarch64-darwin = {
        platform = "darwin_aarch64";
        hash = "sha256-ZfIqTwR3OOx0JmezJH6Daobr8G6rwSZVw97gBjfjeGY=";
      };
    };
    "4.35.0" = {
      x86_64-linux = {
        platform = "linux";
        hash = "sha256-colZekRUMkbJInuMrlAXZ+CVzhf21Ei5X8So3Jcmj20=";
      };
      aarch64-linux = {
        platform = "linux_aarch64";
        hash = "sha256-yPD4o5IOg5cYsTQ+Z4H9gKPpsQJPvNcHjrMPVOgGsCg=";
      };
      x86_64-darwin = {
        platform = "darwin";
        hash = "sha256-C0O+XH7Ps2AWVmpBAFq2K9sEdD5r/Vg35F95bvR1C04=";
      };
      aarch64-darwin = {
        platform = "darwin_aarch64";
        hash = "sha256-wMbzTzW6HcxcSl/RBv76uetehGlxJiTdLIaNUbYxd8I=";
      };
    };
  };
  sources = releases.${version} or (throw "unsupported Lean release: ${version}");
  system = pkgs.stdenv.hostPlatform.system;
  source = sources.${system} or (throw "unsupported Lean host system: ${system}");
in
pkgs.stdenvNoCC.mkDerivation {
  pname = "lean4";
  inherit version;
  src = pkgs.fetchurl {
    url = "https://github.com/leanprover/lean4/releases/download/v${version}/lean-${version}-${source.platform}.tar.zst";
    inherit (source) hash;
  };
  sourceRoot = "lean-${version}-${source.platform}";
  nativeBuildInputs = [
    pkgs.zstd
  ]
  ++ lib.optionals pkgs.stdenv.hostPlatform.isLinux [
    pkgs.patchelf
  ];
  dontConfigure = true;
  dontBuild = true;
  dontStrip = true;
  installPhase = ''
    runHook preInstall
    mkdir -p "$out"
    cp -R . "$out/"
    runHook postInstall
  '';
  postFixup = lib.optionalString pkgs.stdenv.hostPlatform.isLinux ''
    for executable in cadical clang lake ld.lld lean leanc leanchecker leanir llvm-ar ${
      lib.optionalString (lib.versionAtLeast version "4.35.0")
        "con-leche con-ron lean4lean leanchecker-paranoid leanexport nanoda_bin"
    }; do
      patchelf --set-interpreter ${pkgs.stdenv.cc.bintools.dynamicLinker} \
        "$out/bin/$executable"
    done
  '';
  doInstallCheck = true;
  installCheckPhase = ''
    runHook preInstallCheck
    "$out/bin/lean" --version | grep -F "Lean (version ${version},"
    "$out/bin/lake" --version | grep -F "(Lean version ${version})"
    test -f "$out/lib/lean/Lean.olean"
    runHook postInstallCheck
  '';
  passthru = {
    inherit toolchainFiles;
  };
  meta = {
    description = "Lean theorem prover and Lake build tool";
    homepage = "https://lean-lang.org/";
    license = lib.licenses.asl20;
    mainProgram = "lean";
    platforms = builtins.attrNames sources;
  };
}
