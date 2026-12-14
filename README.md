# Uniform polynomial bounds for Hilbert irreducibility under GRH

Manuscript by **Quanyu Tang, Lei Wu, Shenhao Xu**.

Codex produced this Lean 4 formalization from the authors’ original informal proof, continuing the existing Lean development.

## Results

Let `P ∈ ℤ[X,Y]` have positive degree in `Y` and be irreducible in `ℚ(X)[Y]`. Write `d` for the total degree, `H` for the largest absolute coefficient, and `M = 2 + d + log(2H)`. Both results assume GRH for the Dedekind zeta functions of number fields of degree at most `d`.

- For every integer `T ≥ 1`, the number of integers `1 ≤ t ≤ T` where specialization fails is at most an absolute effective constant times `√T · d² · (M + log(2T)) · log(2T)`. Failure means that `P(t,Y)` vanishes, drops in `Y`-degree, or is reducible over `ℚ`.
- There is a positive prime `t` at most an absolute effective constant times `d⁴ · M² · log(2M)⁴` such that `P(t,Y)` is irreducible over `ℚ` and retains its original degree in `Y`.

The two statements are in [Challenge.lean](Challenge.lean), and the checked proofs are in [Solution.lean](Solution.lean).

## Proof

The proof compares weighted prime-ideal counts in the specialization fibers with point counts on the primitive plane curve. A triangular weight on the primes allows the use of Tau Ceti’s first Riesz explicit formula. The bad primes are controlled using an integral determinant from Ruppert’s irreducibility criterion. Stacks supplies the Hasse–Weil bound on the normalization of the projective plane curve. The sinc weight gives uniform residue-class mass for the comparison, and an explicit Chebyshev bound gives the prime specialization.

The proof constructs the absolute constants from fixed numerical factors, log derivatives of the gamma factors at a fixed point, and convergent gamma-correction series bounded by a rational summable majorant. The Lean statements quantify the resulting positive real constants before the polynomial and specialization range.

## Verification

The compiler and dependency revisions are pinned in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). The statement and proof modules are configured in [comparator.json](comparator.json). The [GitHub Actions workflow](.github/workflows/formalization.yml) checks the repository layout and elaborates the Challenge on each push. Its manual Linux job builds the proofs and runs Comparator.

The vendored Stacks and Tau Ceti files retain their upstream licenses. Their source inventories identify the pinned revisions. Their compatibility records include the declaration renames that let Comparator load both libraries in one environment. [Stacks inventory](vendor/stacks/UPSTREAM-SOURCE.json) · [Stacks compatibility record](vendor/stacks/COMPATIBILITY.json) · [Tau Ceti inventory](vendor/tauceti/UPSTREAM-SOURCE.json) · [Tau Ceti compatibility record](vendor/tauceti/COMPATIBILITY.json)
