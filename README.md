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
| Uniform comparison at slope $5/72$ | [Paper.separation, Paper.slow](SpechtRankSeparation/Paper.lean), [Paper.ranks](SpechtRankSeparation/PaperCases.lean) | A [Point](SpechtRankSeparation/Spectral.lean) with $\phi(\mathrm{MM}_2)\ge 2^{9/4}$ |
| Products of different forms | [Paper.mixed](SpechtRankSeparation/Paper.lean) | The same point and the same constant |
| Explicit $L/17-1000$ lower bound | [Paper.effective](SpechtRankSeparation/Paper.lean) | The same matrix point |
| Two polynomial operators | [Operator.classification](SpechtRankSeparation/OperatorRows.lean), [Operator.exact_length, Operator.optimal](SpechtRankSeparation/OperatorOptimal.lean) | Linear algebra over the complex numbers |
| Extreme exponents at $t=N/3$ | [Sharp.first_exponent](SpechtRankSeparation/Sharp.lean), [Paper.sharp](SpechtRankSeparation/Paper.lean) | The last layer uses [Liu's fixed-site partition estimate](SpechtRankSeparation/PaperInputs.lean) |
| Intermediate price for $1/3\le t/N\le17/50$ and $6J/N\le47/50$ | [Paper.middle](SpechtRankSeparation/Paper.lean) | The matrix point, with a common threshold for $J$ |
| Uniform $L/17-O(1)$ lower bound through $t/N=17/50$ | [Paper.extended, Paper.extended_scales](SpechtRankSeparation/Paper.lean) | The two points may differ |

The constant $1000$ applies at slope $1/17$ in the stable range.
The constants for $5/72$ and for the extension above $1/3$ are unspecified.
Beyond the stable range, determine $J$ after eliminating the dependent
coordinates. The last independent index is
$\lfloor t/2\rfloor-\max(0,\lceil(3t-N)/2\rceil)$.
[OutsideRelations](SpechtRankSeparation/OutsideRelations.lean) characterizes
all relations by divisibility of the coefficient polynomial.

The comparisons start with a coefficient expansion. The versions
`Paper.separation_invariant`, `Paper.effective_invariant` and
`Paper.extended_invariant` also take [Rosas's equal-shape multiplicity
formula](SpechtRankSeparation/PaperInputs.lean). The identification
with the Specht module and the existence of the spectral points are
external.

Lean derives the matrix values from the two-by-two case, proves
monotonicity under the polynomial degenerations by interpolation and
compares the chosen point with asymptotic rank. The main comparison
and the effective estimate are independent of the partition point.
For the sharp endpoint and the extension, Lean derives
[BoundaryInput](SpechtRankSeparation/BoundaryConclusion.lean) from the
unsigned partition estimate at one fixed point. This includes the
harmonic projection, restoration of the degrees, realization of the
polynomial operators and the error estimate for mixed coefficients.
For the same restriction $S$ in Lemma 9.3,
[BoundaryWork.relative_recovery](SpechtRankSeparation/BoundaryTransfer.lean)
bounds the ordinary error rank above and the point value of $S$ below
by half the actual value of the harmonic partition tensor.

## Proof components

- [RankOrbit](SpechtRankSeparation/RankOrbit.lean), [FlagBernoulli](SpechtRankSeparation/FlagBernoulli.lean) and [Rank](SpechtRankSeparation/Rank.lean) give orbit spanning, the triangular change of basis and the rank bounds.
- [BidirMinor](SpechtRankSeparation/BidirMinor.lean) uses opposite harmonic corrections. [VacantSelect](SpechtRankSeparation/VacantSelect.lean) selects the occupied blocks. [StrongToeplitz](SpechtRankSeparation/StrongToeplitz.lean) supplies an elementary coefficient bound.
- [StrongTable](SpechtRankSeparation/StrongTable.lean) checks nineteen positive endpoints. [StrongNum](SpechtRankSeparation/StrongNum.lean) covers all densities. At density $1/3$ the construction uses exactly $6J$ points.
- [SpectralCredit](SpechtRankSeparation/SpectralCredit.lean) supplies the same active maps for all eligible points. [SpectralPartition](SpechtRankSeparation/SpectralPartition.lean) prices the full partition array before harmonic restriction.
- [EndpointMargins](SpechtRankSeparation/EndpointMargins.lean) checks the nineteen rational margins. [Appendix](SpechtRankSeparation/Appendix.lean) checks both row choices at shared endpoints and the loss of 676 in natural units.
- [OutsideMinor](SpechtRankSeparation/OutsideMinor.lean) and [OutsideBounds](SpechtRankSeparation/OutsideBounds.lean) keep the price through the binomial estimates, including the residual endpoint $r/n=4/9$. The loss is $1800+4/\ln 2$ bits.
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
