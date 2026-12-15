# zigzag-testing

Home of the zigzag testing method: its model, its proofs and its receipt
schema. Read `ROADMAP.adoc` first; it holds the owner's rulings and the
state of each stage.

## Rules

- **Checked or conjecture.** Mark every claim as one or the other. A proof
  is checked only when `bash scripts/check-proofs.sh all` passes.
- **Never repeat a status document as a result.** Run the gate.
- **Proof policy.** Theory in Agda under
  `--safe --without-K --cubical-compatible`, rechecked in Rocq and Lean
  (no Mathlib). APIs in Idris 2. No `postulate`, `Admitted`, `sorry`,
  `believe_me` or `assert_total`. The normative text is PROOF-POLICY in
  `metadatastician/standards`.
- **No grade is assigned here.** Mathesis derives grades from machine
  receipts. Without one, a claim is `ungraded`.
- **A failing experiment is reported**, with its numbers, under
  `docs/experiments/`.
- **No Python.**
- **Do not write a chora deed** or change licences or policy text.

## Commands

```
bash scripts/check-proofs.sh all            # Agda, Rocq, Lean, Idris 2
bash scripts/check-proofs-selftest.sh all   # negative controls for the gate
```

Each takes one leg name (`agda`, `rocq`, `lean`, `idris`) in place of `all`.

## Layout

- `proof/agda` — proofs of record. `ZigzagScaffold` (model), `ZigzagFrame`
  (ZZ-5, ZZ-7), `ZigzagCrossing` (what a route crosses), `ZigzagMeasure`
  (suite coverage), `ZigzagTrace` (independence and trace equivalence).
- `proof/rocq`, `proof/lean` — recheck legs.
- `proof/idris` — API shape; not proofs of record.
- `docs/assessments`, `docs/experiments`, `docs/proposals`.
