# A dichotomy at the critical regularity for parameter-dependent Poisson operators in Besov spaces

Lean 4 formalisation (Lean v4.36.0, Mathlib v4.36.0) accompanying the paper
`paper/poisson_besov_critical_regularity_dichotomy.pdf` by Dmitry Serikov.

## The question

For `μ ≥ 0` let `K_μ g` be the bounded solution `u` of `(1 + μ² - Δ) u = 0` in the half-space with boundary values `g`, and
`⟨μ⟩ = (1 + μ²)^(1/2)`. This is the simplest example of a parameter-dependent Poisson operator.
R. Denk, N. Lindemulder and J. Seiler (*R-boundedness of Poisson operators*, J. Math. Pures Appl. 216 (2026), 103974,
arXiv:2504.17557) proved for `2 < p < ∞`, `s ≥ 0` and Poisson operators of order `d ≤ 0` that the operators
`⟨μ⟩^(-s-θd+r/p-ε) K_μ` are `R`-bounded from `B^s_{pp}` to `H_p^{s-(1-θ)d+(1-r)/p}` for every `ε > 0`, and left open whether a
result of this kind holds with `ε = 0`.

## What is proved in Lean

The boundary space `V` is any finite-dimensional real inner product space. The operators act on Schwartz functions, and the
norm of `B^s_{p,q}(V)` is the usual one, defined by a smooth dyadic resolution of unity (`DyadicCutoff.besovNorm`). The target is
`L^p` of the half-space or `L^ρ((0, ∞); L^p(V))`.

* `halfSpace_diagonal_iff`: for `2 < p < ∞` and `s ≥ 0` the operators `⟨μ⟩^(1/p) K_μ` are uniformly bounded from `B^s_{p,p}` to
  `L^p` of the half-space if and only if `s > 0`. So for `s = 0`, `d = 0`, `r = 1` the bound with `ε = 0` fails, already for the norms.
* `critical_log_growth`, `not_uniformBound_zero`: for `s = 0`, `1 < p < ∞` and `q > min(p, 2)` the norm on `B^0_{p,q}` is at least
  `c (log₂ μ)^(max(1/2, 1/p) - 1/q)`.
* `uniformBound_of_pos`: the uniform bound for `s > 0`, `1 ≤ p < ∞` and all `q`.
* `uniformBound_two_iff`: for `p = 2` and `s ≥ 0` the bound is uniform if and only if `s > 0` or `q ≤ 2`.
* `not_rBounded`, `not_rBounded_besov`: for `1 ≤ p < 2` the set `{⟨μ⟩^(1/p) K_μ}` is not `R`-bounded into `L^p` of the half-space,
  for boundary data in any `B^s_{p₀,q}`, `s ∈ ℝ`.

## What is proved in the paper only

The following results have complete proofs in the paper, based on theorems of Denk, Lindemulder and Seiler, on Mikhlin's theorem and on
interpolation. They are not formalised.

* For `2 ≤ p < ∞` and `s > 0` the statement with `ε = 0` is true, for all Poisson operators of the class considered there and all
  `d ≤ 0`, `0 ≤ r, θ ≤ 1`, including `R`-boundedness and the target space `H_p^{s-(1-θ)d+(1-r)/p}`. The Lean theorems for `s > 0` give
  only uniform bounds, for one operator family and with values in `L^p` or `L^ρ(L^p)`.
* For `s = 0` and `q > min(p, 2)` the logarithmic lower bound holds for all target spaces of smoothness `-(1-θ)d+(1-r)/p`.
* `R`-boundedness between Besov spaces with the same `q` fails for `q < max(p, 2)`.
* The uniform bound for `s = 0` and `q ≤ min(p, 2)`, except for the cases `q = 1` and `p = 2`, which are formalised.

Mathlib has no Besov spaces of distributions, no function spaces of fractional smoothness on a half-space, and no
`L^p` multiplier theorem of Mikhlin type (Mathlib contains Bessel potential spaces on the whole space in `Mathlib.Analysis.Distribution.Sobolev`); this determines the choice of the formalised statements. Besov spaces `B^s_{p,q}` of tempered distributions, Schwartz density, the `L^p` embeddings for `s > 0` and `(s, q) = (0, 1)`, and the Littlewood–Paley theorem in `L^p` are available in the Tau Ceti library (`TauCetiProject/TauCeti`, revision `a6aa3845`, `TauCeti.BesovSpace`), which targets a later Lean version; the present repository depends on Mathlib only. The case `p < 2 ≤ q`, `s > 0` of `R`-boundedness
between Besov spaces is not treated.

## Relation to earlier work

The obstruction to `R`-boundedness for `p < 2` is essentially due to F. Hummel (J. Evol. Equ. 21 (2021), 1945–2007,
arXiv:2001.04239, Proposition 4.13), who also obtained `R`-bounds without loss for `p > 2` in related spaces; the paper explains which part
of the positive result can be derived from these. That `B^0_{p,q}` is contained in `L^p` if and only if `q ≤ min(p, 2)` is
classical. We are not aware of an earlier answer to the question of Denk, Lindemulder and Seiler.

## Modules

| Module | Content |
|---|---|
| `Poisson` | the operators, their continuity, duality, the norms on the half-space |
| `Besov` | the dyadic resolution of unity and the Besov norm |
| `Subordination` | the subordination formula for `e^(-ay)` |
| `Contraction` | the kernel of `K_μ` and the bounds on `L^p` |
| `Embedding` | embeddings of Besov spaces in `L^p` |
| `Packets` | trains of wave packets and their norms |
| `LowerBound` | lower bounds for `K_μ` on trains |
| `Dichotomy` | the results on uniform boundedness |
| `Rademacher` | the failure of `R`-boundedness for `p < 2` |

`AxiomAudit.lean` prints the axioms of every declaration. `scripts/declaration_inventory.py` compares the declarations of the compiled
library with that file and with the names in the paper. `scripts/verify_poisson_besov_critical_dichotomy.py` runs numerical sanity checks
of the formulas and inequalities in floating-point arithmetic.

## Building

```
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

## License

Apache 2.0, see `LICENSE`.
