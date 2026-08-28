# Roadmap

Compactness of a two-good budget set is not proved; convexity is (B07). A compactness proof would need explicit non-negativity and a bounded price vector, then `IsCompact` on a closed bounded subset of `ℝ²`. That is the first structural gap called out in the README.

Karush–Kuhn–Tucker, revealed preference, and general constrained optimisation APIs are intentionally absent. Adding KKT would require Lagrange multipliers, constraint qualifications, and a maintenance commitment this catalogue does not make.

Average cost at `q = 0` and linear cost at `α = 0` are excluded by hypothesis rather than encoded in extended reals. A follow-up that handles boundary points needs a separate economic interpretation, not a silent `if q = 0 then 0` branch.
