{
  pkgs,
  src,
  compilerRoot ? src,
  release,
}:
let
  lib = pkgs.lib;
  isLean = release.language == "lean";
  darwinLean = isLean && pkgs.stdenv.hostPlatform.isDarwin;
  isLibrary = release.library or false;
  hasNativeZig = isLean && (release ? zig);
  hasZig = !isLean || hasNativeZig;
  hasLeanSysroot = !isLean && (release ? lean_toolchain) && release.lean_toolchain != null;
  # The driver certifies this count against the immutable source ledger.
  isConsumer =
    if !hasZig then
      false
    else if
      release ? zig_claim_count && builtins.isInt release.zig_claim_count && release.zig_claim_count == 0
    then
      true
    else
      throw "Zig release requires a certified zero claim count";
  workspaces = release.workspaces or [ ];
  # A library builds with the official Zig release its consumers have; an
  # application with zig-consumer, built from source.
  isOfficialZig = (release.zig_compiler or "zig-consumer") == "zig";
  zig =
    if isOfficialZig then
      import ./zig-official.nix {
        inherit pkgs;
        version = release.zig;
      }
    else
      import ./zag.nix {
        inherit pkgs;
        version = release.zig;
        consumer = isConsumer;
        sourceRoot = compilerRoot;
      };
  lean4 =
    if hasLeanSysroot then
      import ./lean.nix {
        inherit pkgs;
        toolchainFiles = [ (src + "/${release.lean_toolchain}") ];
      }
    else
      null;
  toolchain =
    if isLean then
      import ./lean.nix {
        inherit pkgs;
        toolchainFiles = [
          (src + "/lean-toolchain")
        ]
        ++ map (workspace: src + "/${workspace.root}/lean-toolchain") workspaces;
      }
    else
      zig;
  nativeZig = zig;
  lakeFlags = lib.optionalString hasNativeZig "-R -Kzig=${nativeZig}/bin/zig ";
  # Programs the release's declared checks run beyond its toolchain.
  checkTools = map (name: pkgs.${name}) (release.check_tools or [ ]);
  nativeInputs = [
    toolchain
  ]
  ++ checkTools
  ++ lib.optional hasLeanSysroot lean4
  ++ lib.optional (libraries != [ ]) pkgs.pkgconf
  ++ lib.optional (hasNativeZig && release.executables != [ ]) pkgs.makeWrapper
  ++ lib.optional (hasZig && pkgs.stdenv.hostPlatform.isDarwin) pkgs.nodejs
  ++ lib.optional hasNativeZig pkgs.python3
  ++ lib.optional hasNativeZig nativeZig;
  libraries =
    map (name: import (./. + "/${name}.nix") { inherit pkgs; }) (release.libraries or [ ])
    ++ lib.optionals darwinLean [
      pkgs.gmp
      pkgs.libuv
      pkgs.openssl
    ];
  siblingDeps = map (
    dep:
    dep
    // {
      tarball = pkgs.fetchurl {
        name = "${dep.name}-${dep.version}.tar.gz";
        url = dep.url;
        sha256 = dep.sha256;
      };
    }
  ) (release.sibling_dependencies or [ ]);
  zigEnvironment = lib.optionalAttrs hasZig zig.buildRunnerEnvironment;
  environment =
    zigEnvironment
    // lib.optionalAttrs (isLean || hasLeanSysroot) {
      LEAN_CC = "${pkgs.stdenv.cc}/bin/cc";
      NIX_LDFLAGS = lib.concatStringsSep " " (
        lib.optional (!darwinLean) "-L${if isLean then toolchain else lean4}/lib"
        ++ lib.optional (zigEnvironment ? NIX_LDFLAGS) zigEnvironment.NIX_LDFLAGS
      );
    }
    // lib.optionalAttrs (darwinLean && hasNativeZig) {
      SDKROOT = pkgs.apple-sdk.sdkroot;
    };
  # An explicit target turns off native framework discovery in the consumer
  # compiler, so a consumer release on Darwin builds for the host target.
  zigTargetArgs =
    (
      if isConsumer && pkgs.stdenv.hostPlatform.isDarwin then
        [ "-Dcpu=baseline" ]
      else
        [ "-Dtarget=${zig.hostTarget or ""}" ]
    )
    # The official Zig hands a compile a dangling dynamic linker path, and finds
    # the native one only through /usr/bin/env, which the sandbox lacks, so its
    # Linux target is static musl and names no dynamic linker.
    ++ lib.optional (
      pkgs.stdenv.hostPlatform.isLinux && !isOfficialZig
    ) "-Ddynamic-linker=${pkgs.stdenv.cc.bintools.dynamicLinker}";
  leanArgs = lib.optional hasLeanSysroot "-Dlean-prefix=${lean4}";
  # The configure options of each Zig command, defined once. The commands below
  # and `configureProfiles` share these lists, so the gate configures what Nix runs.
  zigBuildArgs = zigTargetArgs ++ [ "--release=small" ] ++ leanArgs;
  zigCheckArgs = zigTargetArgs ++ lib.optional hasLeanSysroot "--release=small" ++ leanArgs;
  zigFlags = "-j$NIX_BUILD_CORES -fno-incremental";
  linuxConsumer =
    pkgs.stdenv.hostPlatform.isLinux && (release.zig_compiler or null) == "zig-consumer";
  zigCheckFlags = zigFlags + lib.optionalString linuxConsumer " \"\${zigCheckMemory[@]}\"";
  # Zig 0.17.0 resolves a dependency's configure inputs under the build root,
  # so builds run there.
  buildRoot = lib.escapeShellArg release.root;
  evidenceBuildRoot = if isLean then "." else release.root;
  evidenceScopes = [
    {
      name = "root";
      build_root = evidenceBuildRoot;
    }
  ]
  ++ lib.optionals (!isLean) (
    lib.imap0 (index: example: {
      name = "example-${toString index}";
      build_root = "${release.root}/${example.root}";
    }) (release.examples or [ ])
  );
  leanOleanDirs = lib.unique (
    [ ".lake/build/lib/lean" ]
    ++ map (
      workspace:
      if workspace.root == "." then
        ".lake/build/lib/lean"
      else
        "${lib.removePrefix "./" workspace.root}/.lake/build/lib/lean"
    ) workspaces
  );
  typst = import ./typst.nix { inherit pkgs; };
  fonts = [
    pkgs.libertinus
    pkgs.libertine
    pkgs.dejavu_fonts
    pkgs.inconsolata
    pkgs.noto-fonts
  ];
  package = pkgs.stdenv.mkDerivation (
    environment
    // {
      pname = release.name;
      version = lib.removePrefix "v" release.version;
      inherit src;
      outputs = [
        "out"
        "evidence"
      ];
      nativeBuildInputs = nativeInputs;
      buildInputs = libraries;
      strictDeps = true;
      dontConfigure = true;
      dontStrip = true;
      preBuild = ''
        export ZIG_LOCAL_CACHE_DIR="$TMPDIR/zig-local-cache/root"
        export ZIG_GLOBAL_CACHE_DIR="$TMPDIR/zig-global-cache"
        export TINY_ZIG_CACHE_LEASE_ROOT="$TMPDIR/zig-cache-leases"
        export TINY_BUILD_RESOURCE_ROOT="$TMPDIR/build-resources"
      ''
      + lib.optionalString (hasZig && siblingDeps != [ ]) (
        "        mkdir -p \"$ZIG_GLOBAL_CACHE_DIR/p\"\n"
        + lib.concatMapStringsSep "\n" (dep: ''
          cp ${lib.escapeShellArg "${dep.tarball}"} "$ZIG_GLOBAL_CACHE_DIR/p/${dep.hash}.tar.gz"
        '') siblingDeps
        + "\n"
      )
      + lib.optionalString isLean ''
        export LEAN_NUM_THREADS="$NIX_BUILD_CORES"
      '';
      buildPhase = ''
        runHook preBuild
      ''
      + (
        if isLean then
          ''
            lake ${lakeFlags}build ${lib.escapeShellArgs release.targets}
          ''
        else
          ''
            (cd ${buildRoot} && zig build ${zigFlags} ${lib.escapeShellArgs zigBuildArgs} --prefix "$out")
          ''
      )
      + ''
        runHook postBuild
      '';
      doCheck = true;
      checkPhase = ''
        runHook preCheck
      ''
      + lib.optionalString linuxConsumer ''
        zigCheckMemory=()
        if [ -r /proc/meminfo ]; then
          read -r ram swap < <(awk '/^MemTotal:/ { ram = $2 } /^SwapTotal:/ { swap = $2 } END { print ram+0, swap+0 }' /proc/meminfo)
          budget=$((16 * 1024 * 1024))
          if (( ram > 0 && ram < budget && ram + swap >= budget + 1024 * 1024 )); then
            zigCheckMemory=(--maxrss "$((budget * 1024))")
          fi
        fi
      ''
      + (
        if isLean then
          lib.optionalString (release.checks != [ ]) ''
            lake ${lakeFlags}build ${lib.escapeShellArgs release.checks}
          ''
          + lib.concatMapStringsSep "\n" (target: ''
            lake ${lakeFlags}exe ${lib.escapeShellArg target} ${
              lib.escapeShellArgs ((release.test_args or { }).${target} or [ ])
            }
          '') release.tests
          + lib.concatMapStringsSep "\n" (workspace: ''
            (
              cd ${lib.escapeShellArg workspace.root}
              lake ${lakeFlags}build ${lib.escapeShellArgs workspace.targets}
              ${lib.concatStringsSep "\n" (
                map (audit: ''
                  lake ${lakeFlags}env lean ${lib.escapeShellArg audit}
                '') workspace.audits
                ++ map (test: ''
                  lake ${lakeFlags}exe ${lib.escapeShellArg test}
                '') (workspace.tests or [ ])
              )}
            )
          '') workspaces
          # The native root's own checks, built as a user's checkout builds
          # them, and each example file elaborated against the built library.
          + lib.concatMapStringsSep "\n" (step: ''
            zig build ${zigFlags} ${lib.escapeShellArgs zigCheckArgs} ${lib.escapeShellArg step}
          '') (release.native.checks or [ ])
          + lib.concatMapStringsSep "\n" (example: ''
            lake ${lakeFlags}env lean ${lib.escapeShellArg example}
          '') (release.examples or [ ])
        else
          lib.concatMapStringsSep "\n" (step: ''
            (cd ${buildRoot} && zig build ${zigCheckFlags} ${lib.escapeShellArgs zigCheckArgs} ${lib.escapeShellArg step})
          '') release.checks
          # Each example builds its steps against the release root, as a user's
          # checkout of the release would.
          + lib.concatStringsSep "\n" (
            lib.imap0 (index: example: ''
              (cd ${buildRoot}/${lib.escapeShellArg example.root} && ZIG_LOCAL_CACHE_DIR="$TMPDIR/zig-local-cache/example-${toString index}" zig build ${zigFlags} ${lib.escapeShellArgs zigCheckArgs} ${lib.escapeShellArgs example.steps})
            '') (release.examples or [ ])
          )
      )
      + ''
        runHook postCheck
      '';
      installPhase = ''
        runHook preInstall
        mkdir -p "$out/share/${release.name}"
        cp -R ${src}/. "$out/share/${release.name}/"
      ''
      + lib.optionalString isLean (
        lib.concatMapStringsSep "\n" (target: ''
          install -Dm755 .lake/build/bin/${lib.escapeShellArg target} "$out/bin/"${lib.escapeShellArg target}
        '') release.executables
      )
      + lib.optionalString hasNativeZig (
        lib.concatMapStringsSep "\n" (target: ''
          wrapProgram "$out/bin/"${lib.escapeShellArg target} \
            --prefix PATH : "${lib.makeBinPath [ nativeZig ]}"
        '') release.executables
      )
      + ''
        mkdir -p "$evidence/manifests"
        if [ -d "$TMPDIR/zig-local-cache" ]; then
          for scope_dir in "$TMPDIR/zig-local-cache"/*; do
            [ -d "$scope_dir/h" ] || continue
            scope_name=$(basename "$scope_dir")
            mkdir -p "$evidence/manifests/$scope_name"
            for manifest_file in "$scope_dir/h"/*; do
              [ -f "$manifest_file" ] || continue
              cp "$manifest_file" "$evidence/manifests/$scope_name/"
            done
          done
        fi
        if [ -d "$TMPDIR/zig-global-cache/h" ]; then
          mkdir -p "$evidence/manifests/root"
          for manifest_file in "$TMPDIR/zig-global-cache/h"/*; do
            [ -f "$manifest_file" ] || continue
            base=$(basename "$manifest_file")
            [ -f "$evidence/manifests/root/$base" ] || cp "$manifest_file" "$evidence/manifests/root/"
          done
        fi
        escaped_pwd=$(printf '%s' "$PWD" | sed 's/\\/\\\\/g; s/"/\\"/g')
        printf '{"source_root":"%s","build_root":%s,"scopes":%s}\n' \
          "$escaped_pwd" \
          ${lib.escapeShellArg (builtins.toJSON evidenceBuildRoot)} \
          ${lib.escapeShellArg (builtins.toJSON evidenceScopes)} \
          > "$evidence/meta.json"
      ''
      + lib.optionalString isLean ''
        cp ${src}/release.json "$evidence/release.json"
        find . -type f -path '*/.lake/build/lib/lean/*.olean' | sed 's|^\./||' | LC_ALL=C sort -u > "$evidence/lean-oleans.txt"
      ''
      + ''
        runHook postInstall
      '';
      passthru = lib.optionalAttrs hasZig { inherit zig; };
      meta = {
        license = lib.meta.getLicenseFromSpdxId (release.license or "AGPL-3.0-or-later");
        homepage = "https://github.com/a-tiny-project/${release.name}";
      }
      // lib.optionalAttrs (!isLibrary) { mainProgram = release.name; };
      doInstallCheck = !isLibrary;
      installCheckPhase = ''
        "$out/bin/${release.name}" --help > "$TMPDIR/help"
        test -s "$TMPDIR/help"
      '';
    }
  );
in
{
  inherit package;
  # Each Zig command's configure options and the release root it runs in. The
  # checks share one list, since a step name does not change the configured graph.
  configureProfiles = lib.optionals (!isLean) (
    [
      {
        variant = "build";
        root = release.root;
        args = zigBuildArgs;
      }
    ]
    ++ lib.optional (release.checks != [ ]) {
      variant = "check";
      root = release.root;
      args = zigCheckArgs;
    }
  );
  shells = {
    default = pkgs.mkShell (
      environment
      // {
        strictDeps = darwinLean;
        packages =
          nativeInputs
          ++ lib.optional darwinLean pkgs.gitMinimal
          ++
            lib.optionals
              (isLean && lib.versionAtLeast toolchain.version "4.35.0" && pkgs.stdenv.hostPlatform.isLinux)
              [
                pkgs.bubblewrap
                pkgs.git
                pkgs.which
              ];
        buildInputs = libraries;
        shellHook = ''
          export TINY_ZIG_CACHE_LEASE_ROOT="''${XDG_CACHE_HOME:-$HOME/.cache}/a-tiny-project/zig-leases"
          export TINY_BUILD_RESOURCE_ROOT="''${XDG_CACHE_HOME:-$HOME/.cache}/a-tiny-project/build-resources"
        '';
      }
    );
  }
  // lib.optionalAttrs (release.paper or false) {
    paper = pkgs.mkShell {
      packages = [
        toolchain
        typst
        pkgs.gnumake
        pkgs.python3
      ];
      TYPST_FONT_PATHS = lib.concatStringsSep ":" (map (font: "${font}/share/fonts") fonts);
    };
  };
}
