# Prescribed-rate Hartree v7 verification recovery, 2026-12-10

This directory freezes evidence against the manuscript hash in
`original_environment_index.json`. Its 50 environments are the denominator;
supporting Lean declarations and dependency modules are never added to it.

The retained baseline is commit `00123d64e1498f83f6e31d22bc7ef0f1633ee427`
and 18 accepted environments. The new complete original item 20 gives
19/50. The explicitly corrected item 6 gives 20/50 for that working revision.
The nonlinear blow-up main theorems (items 1 and 50) remain unverified.

## Reproduce the public aggregate check

Use the committed `lean-toolchain` and `lake-manifest.json` without updates.
In a checkout of this branch with the pinned Lake dependencies available:

```bash
lake exe cache get
lake build HBL.V7.RecoveredBaselineAudit
lake env python3 verification/v7_recovery_20261210/replay_strict.py \
  --jobs 1 --module HBL.V7.RecoveredBaselineAudit
```

The first build prepares dependencies. The Python runner then invokes
`lean --trust=0 -DwarningAsError=true` on the aggregate source, validates the
actual exit status, requires all 104 named reports exactly once, and accepts
only `propext`, `Classical.choice`, and `Quot.sound` as axioms. This command
does not assume that the 50-environment manuscript is proved.

The recorded local run used an explicit LEAN_PATH with source-matched old
artifacts plus newly compiled modules. Provenance is separated in
`dependency_provenance.json`. Three changed base modules were rebuilt from
the current source. No historical artifact is labeled a new compilation.
The final aggregate trust-zero check rechecked the imported public proofs.

The 95 retained public audit declarations and 9 new declarations are listed
in `baseline_axiom_targets.json`; their number is not a manuscript ratio.
`strict_replay_result.json` and `strict_logs/` contain actual local evidence.

Historical private item 11 and item 17 sources were recovered separately
and have not been published here. Their status is described in the final
verification manifest. Do not import old flat `Item16Original` and the public
`HBL.V7.DotItem16.Item16Original` in the same Lean environment: they declare
the same historical names.

For the mathematical scope and outstanding paper corrections, see
`REPLAY_SCOPE_CN.md` and `HBL/V7/RESUME_20261210_CN.md`.
