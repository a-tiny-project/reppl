# RePPL mathematical dependencies

- **Purpose:** The reviewed Problib and Trust source closure used by the unified
  [RePPL library](../RePPL.lean).

## Use

Run from the release root with the pinned Lean toolchain:

```sh
lake build RePPL
lake build RePPL.Axioms
```

- The package requires `problib` and `trust` by local path, with no Mathlib
  dependency.
- The dependency packages supply the exact transitive sources for this audit.
- [Audit](../RePPL/Axioms.lean): Checks every registered claim and the `RePPL`
  package, permitting only the axioms `propext`, `Quot.sound`, and
  `Classical.choice`.
- Explicit mathematical hypotheses and host realization obligations remain
  premises.

## License

AGPL-3.0-or-later. See [LICENSE](../LICENSE).
