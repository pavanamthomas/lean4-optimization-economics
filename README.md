# lean4-optimization-economics

Lean 4 + mathlib notes on small optimisation and budget models: an explicit domain, the hypotheses the proof actually uses, a theorem, and (when it matters) a counterexample that the informal reading would have missed.

Economic language appears only in comments that name a model. If a sentence is not a Lean theorem, it is not a claim of the project. No `sorry`, `admit`, or custom `axiom`.

`OptimizationEconomics/` has executable cases at three difficulties, plus fifteen review cases that keep a defective candidate in comments and a corrected compiling statement beside it.

## Formal theorem versus informal reading

| Layer | Status here |
| --- | --- |
| A Lean `def` or `theorem` | Mathematical content. Domains, quantifiers, and inequality directions are exact. |
| A comment labeled `ECONOMIC INTERPRETATION` | Informal reading. Not a theorem. Lean does not see it. |
| A comment labeled `DEFECTIVE FORMALIZATION` | A rejected candidate. Not an executable declaration. |

Examples:

- `StrictMono (fun x : ℝ => x)` is a theorem. “More of the good is better” is not.
- `budgetSet p₁ p₂ m ⊆ budgetSet p₁ p₂ m'` under `m ≤ m'` is a theorem. “Demand rises with income” is not.
- Existence of a maximizer of `x + y` on the unit budget simplex is a theorem. Uniqueness of that maximizer is false, and is proved false.

I prefer a small theorem that matches the intended model over a large theorem that compiles only after changing the model. Existence, uniqueness, and existence+uniqueness stay separate. `IsMaxOn f s x` is a comparison property; a maximizer also needs `x ∈ s`.

## Toolchain

| Item | Pin |
| --- | --- |
| Lean toolchain file | `leanprover/lean4:v4.33.0` |
| Lean 4 release | `4.33.0` (`x86_64-unknown-linux-gnu`, commit `d8b18978322de05a8f3dba51ef03cf5461676c17`) |
| mathlib input revision | `v4.33.0` in `lakefile.toml` |
| mathlib git revision | `db584cd6d46c92f209a44c0f1c829460d327499d` in `lake-manifest.json` |

These values were read from `lean --version`, `lean-toolchain`, and `lake-manifest.json` after `lake update` on the machine that produced the first successful `lake build`. Do not treat an unpinned `mathlib` `master` as the same environment.

## Layout

```
OptimizationEconomics.lean          library root
OptimizationEconomics/
  Basic.lean                        shared maps and budget sets
  Feasibility.lean                  constraints, empty/nonempty sets, boundaries
  Inequalities.lean                 linear inequalities used as constraints
  Objectives.lean                   affine, quadratic, elementary polynomial maps
  Monotonicity.lean                 Monotone / StrictMono, constrained comparison
  Optimization.lean                 interval optima, squares, finite choice
  BudgetConstraints.lean            two-good budget set
  Utility.lean                      controlled utility maps
  ProductionCost.lean               linear production and cost algebra
  ComparativeStatics.lean           parameter implications
  ExistenceUniqueness.lean          EVT, compactness, missing maxima
  ReviewerCases.lean                semantic defects and corrections
scripts/build_and_check.sh
scripts/check_no_sorry.sh
CASE_INDEX.md
MODEL_ASSUMPTIONS.md
AUDIT_CHECKLIST.md
```

## Mathematics covered

- Nonnegativity, positivity, intervals, linear inequalities, empty versus nonempty sets
- Affine, quadratic, and cubic objectives
- Monotonicity and strict monotonicity
- Maximization/minimization on closed intervals, unique minima of squares, finite choice
- Two-good budgets `p₁ x + p₂ y ≤ m` with explicit signs
- Utility maps `u(x)=x`, `u(x,y)=x+y`, weighted linear utility, corner versus simplex optima
- Linear production and cost, average cost, difference quotients
- Comparative statics of income, prices, resource bounds, and slopes
- Compactness of `Icc`, continuity of affine maps, extreme value theorem
- Existence versus uniqueness versus neither

`MODEL_ASSUMPTIONS.md` lists, for the actual theorems here, the Lean type, mathematical domain, required hypothesis, why it is required, and what fails if it is omitted. Hidden domain conventions are treated as defects (`ReviewerCases.lean`).

## Build

```bash
lake exe cache get
lake build
```

or `bash scripts/build_and_check.sh`. The check script prints the toolchain, the mathlib revision from `lake-manifest.json`, rejects `sorry` / `admit` / custom `axiom` in project `.lean` files (excluding `.lake`), and runs `lake build`.

CI (`.github/workflows/ci.yml`) runs that search, then `leanprover/lean-action@v1` with `build: true` and `use-mathlib-cache: true`. `nanoda` is not enabled. Defective candidates live in comments.

## What is not proved

- No general constrained-optimisation API, no Karush–Kuhn–Tucker theorem, no revealed-preference theory.
- Two-good compactness of `budgetSet` is not proved; convexity is (case B07). Compact extrema are proved on real intervals (`Icc`).
- Average cost and linear cost use division and therefore exclude `q = 0` or `α = 0` by hypothesis. Those points are not given a separate extended-real encoding.
- Continuity is used for the extreme value theorem. Several named optima (linear objectives on `Icc`, `x^2` on `ℝ`) are identified algebraically without analysis.
- Downstream mathlib axioms (classical logic, quotients, …) are those of mathlib. This project does not add axioms.

`lake build` does not fill those gaps.

## License

Apache License 2.0. See `LICENSE`.
