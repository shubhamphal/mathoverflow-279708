# mathoverflow-279708

Lean 4 formalization resolving [MathOverflow question 279708](https://mathoverflow.net/questions/279708) (posed by Yemon Choi en a marre) and Problems 7(A) and 7(C) of W. Timothy Gowers, *Polytope approximations of the unit ball of l_p^n* (Cambridge Univ. Press, 1999, [doi:10.1017/9781009701761.010](https://doi.org/10.1017/9781009701761.010), p. 107).

## Main results

- **Sharp factor-two Orlicz equivalence and minimax theorem** (`stSpace_luxemburg_amemiya_sandwich`, `mathoverflow_279708_sharp_two`, `mathoverflow_279708`, `stSpace_simultaneous_constant_two_sharp`, `stSpace_minimax_orlicz_constant_eq_two`): every discrete ST-space `(R^n, ||.||_w)` carries a canonical globally convex nondegenerate Orlicz function `F_w` satisfying `||x||_{F_w}^{Lux} <= ||x||_w <= ||x||_{F_w}^{Orl} <= 2 ||x||_{F_w}^{Lux}`, while the three-block spaces `Y_m = S^{m^3 - m^2} T^{m^2 - m} S^{m - 1}(R)` force ratio at least `2 - 2/m + 1/m^2` against every generalized Orlicz function for both the Luxemburg and Amemiya-Orlicz norms (`C* = 2`), complemented by the `(1/2, 8)` discrete greedy converse (`discrete_orlicz_to_stSpace_renorming`) and infinite sequence spaces `l_U = l_{F_U}` (`stSeqSpace_luxemburg_amemiya_sandwich`).
- **Continuous function ST-spaces, Gowers limit spaces, and smooth converse** (`funcSTSpace_embedding_and_sandwich`, `funcSTNorm_growth_comparison`, `limitGowersSpace_duality_and_sandwich`, `halfLineGowersSpace_and_fenchel_duality`, `orlicz_to_gowers_bijective_renorming`): lifts isometric duality and the factor-`2` sandwich to continuous function ST-spaces and limit spaces on `(0, t]` and `(0, infty)`, proves pointwise growth comparison, establishes exact Legendre-Fenchel conjugacy `(F_lambda)* = F_{lambda*}`, and constructs a bijective converse recovering every smooth Young `N`-function.
- **Polytope complexity dichotomy** (`stUnitBall_polytope_and_facet_duality`, `geometric_block_stPolytope_single_exp`, `lp_and_orlicz_dyadic_stPolytope_approximation`, `alternating_stPolytope_superexponential`): establishes polar facet duality `f(B_w) = v(B_{w*})`, proves `max(v, f) <= exp((3 + 4 / (sqrt(alpha) - 1)) n)` for every `alpha`-geometric block ST-polytope (`alpha > 1`) yielding explicit logarithmic-alternation single-exponential polytopes for `l_2^{4^L}` (`e^{7 n}`), all `l_p^n` (`e^{13 n}`), and all normalized Orlicz spaces (`e^{13 n}`), and proves `min(v, f) >= (2/3) 2^m (2m + 1)! > (2m + 1)!` on both `(ST)^m(R)` and `(TS)^m(R)` for every `m >= 1`.

## Repository layout

- `Mathoverflow279708.lean` -- self-contained definitions and complete proofs of all 22 exported theorems.
- `Challenge.lean` and `Solution.lean` -- statement and solution entrypoints checked by `comparator.json`.
- `paper/mathoverflow_279708.tex` and `paper/mathoverflow_279708.pdf` -- companion exposition with line-anchored declaration table.
- `formalization.yaml` -- [Palomar](https://submit.palomar-registry.org/) `v0.4` metadata record.

## Verification

Toolchain: `leanprover/lean4:v4.35.0-rc2` with Mathlib `v4.35.0-rc2` (see `lean-toolchain` and `lakefile.toml`).

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

## License

Apache License 2.0 (see `LICENSE`).
