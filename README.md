# Tensor Rank along the Invariant Flag of Two-Row Specht Modules

[Preprint PDF](paper/main.pdf) · [LaTeX source](paper/main.tex)

All nonzero invariant trilinear forms on the complex Specht module
$[N-t,t]$ have three flattening ranks equal to the dimension $d$.
Which sequences have tensor rank larger than every constant multiple of $d$?

For $1\le t\le N/3$, take the intersection basis $F_j$ in the paper.
Let $J$ be the last nonzero index of $T=\sum_{j=0}^J c_j F_j$ and put
$L=J\log_2(N/t)$. One constant works for every size, all coefficients
and every normalized spectral point $\phi$ satisfying
$\phi(\mathrm{MM}_2)\ge 2^{9/4}$.

$$
5L/72-C\le\log_2(\phi(T)/d)
\le\log_2(\widetilde R(T)/d)\le\log_2(R(T)/d)
\le\log_2(R_{\mathrm{sym}}(T)/d)\le L+1 .
$$

Each rank ratio stays bounded exactly when $L$ does, and tends to
infinity exactly when $L$ does. At any limiting density in $(0,1/3]$,
the three ratios can diverge arbitrarily slowly along the same sequence.
The common point also gives bounds on products of different forms.

## Results and hypotheses

| Result | Main Lean declarations | Inputs |
| --- | --- | --- |
| Uniform comparison at slope $5/72$ | [Strong.separation, Strong.ratio_scales, Strong.slow_all](SpechtRankSeparation/StrongMain.lean) | Strong.Fixed supplies the matrix point estimates and domination by asymptotic rank |
| Products of different forms | [Strong.mixed](SpechtRankSeparation/StrongMixed.lean) | The same matrix estimate with basis consistency, multiplicativity and domination by decomposition length |
| Explicit $L/17-1000$ lower bound | [Effective.lower](SpechtRankSeparation/Effective.lean) | [Order.Point](SpechtRankSeparation/OrderPoint.lean) also allows weights and vectors to vary with the copy, and comparisons between finite arrays |
| Two polynomial operators | [Operator.classification](SpechtRankSeparation/OperatorRows.lean), [Operator.exact_length, Operator.optimal](SpechtRankSeparation/OperatorOptimal.lean) | Linear algebra over the complex numbers |
| Extreme exponents at $t=N/3$ | [Sharp.first_exponent, Sharp.last_exponent](SpechtRankSeparation/Sharp.lean) | Only the last layer uses BoundaryInput |
| Uniform $L/17-O(1)$ lower bound through $t/N=17/50$ | [Outside.separation, Outside.ratio_scales](SpechtRankSeparation/OutsideUniform.lean) | [Outside.Matrix](SpechtRankSeparation/OutsideMinor.lean) and BoundaryInput, possibly from different points |

The constant $1000$ applies at slope $1/17$ in the stable range.
The constants for $5/72$ and for the extension above $1/3$ are unspecified.
Beyond the stable range, determine $J$ after eliminating the dependent
coordinates. The last independent index is
$\lfloor t/2\rfloor-\max(0,\lceil(3t-N)/2\rceil)$.
[OutsideRelations](SpechtRankSeparation/OutsideRelations.lean) characterizes
all relations by divisibility of the coefficient polynomial.

The comparisons start with the coefficient expansion. The versions named
`separation_invariant` also take the dimension of the invariant space from
Rosas's formula. This dimension and the identification with the Specht
module are external. The Lean proofs establish implications from the
stated spectral inputs. The paper explains how matrix multiplication and
spectral duality supply a point and proves the transfer from Liu's
partition estimate to [BoundaryInput](SpechtRankSeparation/Main.lean).
That transfer, including the tensor realization of the polynomial operators,
is outside Lean. The main comparison uses neither the partition bound
nor a local limit theorem.

## Proof components

- [RankOrbit](SpechtRankSeparation/RankOrbit.lean), [FlagBernoulli](SpechtRankSeparation/FlagBernoulli.lean) and [Rank](SpechtRankSeparation/Rank.lean) give orbit spanning, the triangular change of basis and the rank bounds.
- [BidirMinor](SpechtRankSeparation/BidirMinor.lean) uses opposite harmonic corrections. [VacantSelect](SpechtRankSeparation/VacantSelect.lean) selects the occupied blocks. [StrongToeplitz](SpechtRankSeparation/StrongToeplitz.lean) supplies an elementary coefficient bound.
- [StrongTable](SpechtRankSeparation/StrongTable.lean) checks nineteen positive endpoints. [StrongNum](SpechtRankSeparation/StrongNum.lean) covers all densities. At density $1/3$ the construction uses exactly $6J$ points.
- [StrongStandalone](SpechtRankSeparation/StrongStandalone.lean) proves the isolated estimate with an extra hypothesis, `ArrayMonotone`. The main argument combines the active construction and the residual diagonal before applying the spectral bound.
- [OrderPrice](SpechtRankSeparation/OrderPrice.lean) and [EffectiveSparse](SpechtRankSeparation/EffectiveSparse.lean) give the separate finite estimate.

## Reproduction

Use Lean 4.35.0 and the mathlib revision pinned by the Lake manifest.
The numerical proof is internal to Lean. It requires no external
certificate generator.

~~~sh
lake build
lake env lean checks/Verify.lean
~~~

The paper is a single file with its figure drawn in TikZ. To typeset
it with pdfLaTeX, run the following in the directory containing main.tex.

~~~sh
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
~~~
