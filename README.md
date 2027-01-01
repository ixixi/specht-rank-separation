# Tensor Rank along the Invariant Flag of Two-Row Specht Modules

[Preprint PDF](paper/main.pdf) · [LaTeX source](paper/main.tex)

Two invariant trilinear forms on the **same complex Specht module** can have tensor ranks differing by an exponential factor. Every one-leg flattening of either form has exactly the same rank, the dimension $d$ of the module. Which feature of the form detects the gap?

**Lean 4 formalization.** Every theorem, lemma, proposition and corollary in this paper has a Lean proof under its stated hypotheses. The proofs assume no unproved external theorems. The [axiom checks](checks/Verify.lean) for the [paper revision](https://github.com/ixixi/specht-rank-separation/tree/0d1f055ef0d0764b893aecee5316ed0bb5c37e0a) report no transitive axiom dependencies beyond `propext`, `Classical.choice` and `Quot.sound`.

For $1\le t\le N/3$, realize $[N-t,t]$ as harmonic functions on the $t$-subsets of $\lbrace 1,\ldots,N\rbrace$. The basis form $F_j$ sums $x_A y_B z_C$ over triples in which $t-2j$ points belong to all three sets and $j$ points belong to each specified pair alone. Every nonzero invariant has a unique expansion $T=\sum_{j=0}^J c_j F_j$ with $c_J\ne0$. Given $N$ and $t$, only **the last nonzero index** is needed to decide whether rank divided by $d$ stays bounded along a sequence.

Put $L=J\log_2(N/t)$. Spectral duality and the lower bound for matrix multiplication give a normalized spectral point $\phi$ with $\phi(\mathrm{MM}_2)\ge 2^{9/4}$. One absolute constant works for every such point, every size and all coefficients.

$$
\frac{5L}{72}-C\le\log_2\frac{\phi(T)}{d}
\le\log_2\frac{\widetilde R(T)}{d}\le\log_2\frac{R(T)}{d}
\le\log_2\frac{R_{\mathrm{sym}}(T)}{d}\le L+1 .
$$

Thus each of the asymptotic, ordinary and symmetric rank ratios stays bounded exactly when $L$ does, and tends to infinity exactly when $L$ does. At any limiting density in $(0,1/3]$ all three can diverge arbitrarily slowly along the same sequence. The common point also gives bounds on products of different forms.

For the exponential gap, take $N=6J$ and $t=2J$. The first form $F_0$ has $\log_2 R(F_0)=Nh(1/3)+O(\log N)$, where $h$ is binary entropy. The balanced partition estimate proved in the appendix shows that **every** combination with $c_J\ne0$ has $\log_2 R(T)$ between $N-O(\sqrt{N\log N})$ and $N$. Both endpoint estimates also hold for the other two ranks.

For the pure forms, [Paper.exponential_gap](SpechtRankSeparation/EndpointResults.lean)
gives the positive limit $1-h(1/3)$ for the logarithm of the rank
ratio divided by $N$. The two ranks may be chosen independently.

## Statements for comparison

The [Challenge](PalomarA2/Challenge.lean) states eight results using
only mathlib imports. The [Solution](PalomarA2/Solution.lean) gives
proofs with the same definitions and statements. The [configuration](comparator.json)
lists the declarations to compare and permits only the three axioms above.

| Declaration in `PalomarA2` | Paper | Content |
| --- | --- | --- |
| `dimension` | §2, after Lemma 2.1 | For $2t\le N$ the harmonic dimension is $\binom Nt-\binom N{t-1}$, with dimension one at $t=0$. |
| `flattenings_and_ranks` | Proposition 2.3 and Lemma 2.4 | For each expansion the three flattenings are injective and the three ranks lie in order between $d$ and $2d(N/t)^J$. |
| `separation` | Theorems 1.1 and A.1, §3 | A spectral point with the required matrix value exists. One constant gives the full chain above at every eligible point, and $L/17-1000$ gives an explicit second lower bound. |
| `invariant_forms` | Theorem 1.1, Proposition 2.3 | Start with any nonzero invariant trilinear form. Obtain its expansion, the three flattening ranks, one common point, and both estimates for all eligible points. |
| `rank_growth` | Corollary 8.2 | Along any sequence each of the three rank ratios and the scale $L$ agree on boundedness and on divergence to infinity. |
| `first_layer` | Theorem 9.1 | The finite bounds for the first layer use natural logarithms. They allow any nonzero scalar and even or odd $t$ at $N=3t$. |
| `last_layer` | Theorem 9.1, Appendix B | At $N=6J$, the binary logarithmic bound holds for every mixture with nonzero last coefficient. |
| `exponential_gap` | Equation (21) | The positive limit for $J=n+1$ holds for every choice of rank on each of the two pure forms. |

Here an expansion has $1\le t$, $3t\le N$, $2J\le t$ and $c_J\ne0$.
The harmonic functions are extended by zero off the layer. The point
in the existence conclusion is additive on direct sums. For the universal
estimates, ordinary subadditivity together with the other laws of
`Point` suffices. The matrix point and the balanced partition point are
constructed separately. Neither existence claim is an extra hypothesis.
The Specht identification, products, slow divergence, polynomial
operators and the extended density range remain in the library outside
these eight statements.

To build the two modules separately, run

~~~sh
lake build PalomarA2.Challenge
lake build PalomarA2.Solution
~~~

The intentional proof holes occur only in the Challenge. The two
modules share declaration names and should be loaded in separate
Lean sessions. The [metadata](formalization.yaml) describes the sources,
earlier work and role of AI in producing and checking the formalization.

## Proof guide

The [included libraries](vendor/README.md) supply the results used to
construct spectral points for matrix multiplication and for balanced partitions.
The two points may differ. The [earlier argument](#which-spectral-inputs-are-used)
that assumes a general local limit theorem is separate from the paper’s proofs.

| Result | Main Lean declarations | Scope |
| --- | --- | --- |
| Two-row Specht module | [TwoRow.specht_eq](SpechtRankSeparation/Polytabloid.lean) | Equality of the polytabloid span and the harmonic kernel |
| Multiplicity and the full invariant basis | [OrbitFlag.equal_shape](SpechtRankSeparation/EqualShapes.lean), [Paper.reduced_basis](SpechtRankSeparation/PaperInputs.lean) | All $2t\le N$, including an empty basis |
| Spectral duality | [ArrayDuality.maximum](SpechtRankSeparation/ArrayDuality.lean), [PowerCoordinates.duality](SpechtRankSeparation/PowerCoordinates.lean) | Finite arrays and arbitrary powers of a flag form |
| Matrix multiplication | [Paper.matrix_lower, Paper.matrix_point](SpechtRankSeparation/MatrixResults.lean) | $\widetilde R(\mathrm{MM}_2)\ge 2^{9/4}$ and a point with at least this value |
| Uniform comparison at slope $5/72$ | [Paper.uniform_invariant](SpechtRankSeparation/MatrixResults.lean), [Paper.separation](SpechtRankSeparation/Paper.lean) | All nonzero invariant forms for $1\le t\le N/3$ and all eligible points |
| Rank ratios and arbitrarily slow divergence | [Paper.rank_scales, Paper.slow_ranks](SpechtRankSeparation/MatrixResults.lean) | All three ranks along the same sequence |
| Products of different forms | [Paper.uniform](SpechtRankSeparation/MatrixResults.lean), [Paper.mixed](SpechtRankSeparation/Paper.lean) | The same point and the same constant |
| Explicit $L/17-1000$ lower bound | [Paper.effective](SpechtRankSeparation/Paper.lean) | The same matrix point |
| Two polynomial operators | [Operator.classification](SpechtRankSeparation/OperatorRows.lean), [Operator.exact_length, Operator.optimal](SpechtRankSeparation/OperatorOptimal.lean) | Linear algebra over the complex numbers |
| Extreme exponents at $t=N/3$ | [Sharp.first_exponent](SpechtRankSeparation/Sharp.lean), [Paper.endpoint](SpechtRankSeparation/EndpointResults.lean) | Both endpoints, including arbitrary mixtures with nonzero top coefficient |
| Intermediate price for $1/3\le t/N\le17/50$ and $6J/N\le47/50$ | [Paper.middle](SpechtRankSeparation/Paper.lean) | The matrix point, with a common threshold for $J$ |
| Uniform $L/17-O(1)$ lower bound through $t/N=17/50$ | [Paper.extension_invariant, Paper.extension_scales](SpechtRankSeparation/EndpointResults.lean) | All nonzero invariant forms in the extended range |

The constant $1000$ applies at slope $1/17$ in the stable range.
The constants for $5/72$ and for the extension above $1/3$ are unspecified.
Beyond the stable range, determine $J$ after eliminating the dependent
coordinates. The last independent index is
$\lfloor t/2\rfloor-\max(0,\lceil(3t-N)/2\rceil)$.
[OutsideRelations](SpechtRankSeparation/OutsideRelations.lean) characterizes
all relations by divisibility of the coefficient polynomial.

The proof starts with the Specht module in the permutation module on
subsets. [OrbitFlag](SpechtRankSeparation/OrbitFlag.lean) expands the
invariant forms by averaging over permutations and using the one-point
completion equations. Complementation gives the full equal-shape
multiplicity formula. [Paper.unique_index](SpechtRankSeparation/PaperCases.lean)
checks uniqueness through the last nonzero coefficient, and
[Paper.flattening_ranks](SpechtRankSeparation/Flattenings.lean) computes
the dimensions of all three spaces of slices.

For two-subsets, [Pairs](SpechtRankSeparation/Pairs.lean) proves
that the harmonic vectors are exactly the symmetric matrices with
zero diagonal and zero row sums. The trace of the product gives
$F_1$, and the sum of the entrywise product gives $2F_0$.

The inequalities apply to every eligible [Point](SpechtRankSeparation/Spectral.lean).
The maximizing point in the duality theorem also satisfies
[direct sum additivity](SpechtRankSeparation/DirectSum.lean).
[PowerCoordinates](SpechtRankSeparation/PowerCoordinates.lean)
extends coordinate decompositions to multilinear maps and proves
the limit formula in the definition of asymptotic rank.
[MatrixCoordinates](SpechtRankSeparation/MatrixCoordinates.lean)
writes the third edge in output order and transfers the matrix
exponent bound to all positive powers. The main comparison and the
effective estimate are independent of the partition point.

For the sharp endpoint and the extension, [Paper.partition_point](SpechtRankSeparation/EndpointResults.lean)
constructs one point for all sizes. [Square](SpechtRankSeparation/Sites/Square.lean)
proves the required symmetry by reflection in the spectral plane.
[Strip](SpechtRankSeparation/Sites/TrianglePrices/Strip.lean) proves
the half-perimeter formula for the three-bit tensor.
[Balance](SpechtRankSeparation/Sites/Balance.lean) derives the uniform
estimate for balanced partitions from these two properties.

Lean derives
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
- [Separation](SpechtRankSeparation/Separation.lean) constructs the three maps of the finite separation lemma for arbitrary complex coefficients.
- [BidirMinor](SpechtRankSeparation/BidirMinor.lean) uses opposite harmonic corrections. [VacantSelect](SpechtRankSeparation/VacantSelect.lean) selects the occupied blocks. [StrongToeplitz](SpechtRankSeparation/StrongToeplitz.lean) supplies an elementary coefficient bound.
- [StrongTable](SpechtRankSeparation/StrongTable.lean) checks nineteen positive endpoints. [StrongNum](SpechtRankSeparation/StrongNum.lean) covers all densities. At density $1/3$ the construction uses exactly $6J$ points.
- [SpectralCredit](SpechtRankSeparation/SpectralCredit.lean) supplies the same active maps for all eligible points. [SpectralPartition](SpechtRankSeparation/SpectralPartition.lean) prices the full partition array before harmonic restriction.
- [EndpointMargins](SpechtRankSeparation/EndpointMargins.lean) checks the nineteen rational margins. [Appendix](SpechtRankSeparation/Appendix.lean) checks both row choices at shared endpoints and the loss of 676 in natural units.
- [OutsideMinor](SpechtRankSeparation/OutsideMinor.lean) and [OutsideBounds](SpechtRankSeparation/OutsideBounds.lean) keep the price through the binomial estimates, including the residual endpoint $r/n=4/9$. The loss is $1800+4/\ln 2$ bits.
- [OrderPrice](SpechtRankSeparation/OrderPrice.lean) and [EffectiveSparse](SpechtRankSeparation/EffectiveSparse.lean) give the separate finite estimate.

## Which spectral inputs are used?

The conclusions in `SpechtRankSeparation.Paper` use the elementary
coefficient estimates in [StrongToeplitz](SpechtRankSeparation/StrongToeplitz.lean)
and the comparison in [StrongMain](SpechtRankSeparation/StrongMain.lean).
The library also preserves an earlier argument in
[BlockLaw](SpechtRankSeparation/BlockLaw.lean) and
[Main](SpechtRankSeparation/Main.lean). In that argument
`Active.LatticeLocalLimit` is a hypothesis. The general local limit
theorem itself is not proved here. None of the results in the paper,
including the auxiliary estimates and the separate effective proof,
use that hypothesis. The old declarations remain in the check list,
where their types display the hypothesis explicitly. In particular
`SpechtRankSeparation.separation` belongs to that earlier argument.
Use `SpechtRankSeparation.Paper.separation` for the comparison at every
eligible point and `SpechtRankSeparation.Paper.uniform_invariant`
for the version including existence and all three flattening ranks.

## Reproduction

Use Lean 4.35.0 and the mathlib revision pinned by the Lake manifest.
The [dependency sources](vendor/README.md) are included with their
provenance and checksums. The numerical proof is internal to Lean and
requires no external certificate generator.

The [replay script](checks/replay.py) builds each module with Lean and
runs the [declaration checks](checks/Verify.lean). Start with the
pinned mathlib build or cache and a new directory outside this project.
The script follows the imports from `SpechtRankSeparation.lean`.
It preserves completed modules and per-module logs across retries.

~~~sh
(cd vendor && sha256sum -c SHA256SUMS)
lake exe cache get
lake env python3 checks/replay.py ../specht-replay --jobs 3
~~~

The import closure of `SpechtRankSeparation` in this distribution
contains 3,239 modules from this repository.

The check of the [paper revision](https://github.com/ixixi/specht-rank-separation/tree/0d1f055ef0d0764b893aecee5316ed0bb5c37e0a) preceded the module changes in this distribution.
That check used the same compiler and options in stages. The included OAI, FixedPointTheorems and Lemmata sources were checked with
`lean -j2 -DautoImplicit=false` or `lean -j1 -DautoImplicit=false`.
That revision added attribution comments to the locally adapted
files for spectral geometry. We checked each source against the one
used to compile it, allowing only that extra notice. We also checked
each of the 385 files with a later notice by compiling the distributed
source separately against the same dependencies. The main verification
used the original compiled files, supplied under a single directory
with module names as paths. The replay then built all the local modules and
the eight files for spectral duality in a separate output directory.
The first pass used one Lean thread per module. After the plane theorem
became available, the replay verified 3,184 external modules and used
3,176 of them. Of the 3,351 modules in the final import closure,
3,349 were reused. Lean compiled `SpechtRankSeparation.EndpointResults`
and the root module, then checked the types, proof terms and axiom
reports for 1,675 declarations. This final check included four imported
results alongside the 1,671 declarations from the paper's library.

## Reusing the external libraries

The proof of the plane theorem imports the BorderVNP development.
For repeated checks, build those imports once in an isolated directory.
The following command builds the three external libraries in this
distribution. The source selection is restricted to the import closure
of the paper library. The command also records
the inputs and outputs in `.vendor-cache.json`. Run the second command
only after a successful local build and keep the digest separately.

~~~sh
lake env python3 checks/replay.py ../checked-libraries --build-cache --jobs 3
sha256sum ../checked-libraries/.vendor-cache.json > ../checked-libraries.sha256
~~~

Use a separate directory for the paper. Pass the saved digest to each
replay. A companion project may reuse the read-only directory and
digest if its source and compiler checks match this module version.

~~~sh
cache_sha=$(cut -d' ' -f1 ../checked-libraries.sha256)
lake env python3 checks/replay.py ../specht-local --jobs 1 \
  --prebuilt ../checked-libraries --cache-sha256 "$cache_sha"
~~~

The [cache check](vendor/cache.py) compares every external source,
every compiled module and its Lean sidecars with the recorded SHA-256
digests. It also checks the compiler version and binaries, the
`autoImplicit` setting and the ordered revisions of mathlib and its
dependencies. Use clean, detached package checkouts and the original
trusted toolchain. The package check reads the revision from each
package's `.git/HEAD`. It does not detect uncommitted changes to mathlib or
its dependencies, or rehash their compiled files. Use a trusted
mathlib build matching those revisions. Compiler checks cover
`lean --version`, the executable and its Lean shared libraries on Linux.
The manifest detects changes in the three included libraries after
a trusted build. It cannot establish the origin of downloaded binaries.
Use only a local cache you trust.

A different manuscript or a change to a local proof leaves the external
cache intact. Changes to local Lake settings may trigger a local rebuild.
The replay rejects a mismatched cache before checking the paper.
In that case restore the original trusted inputs or build the changed
libraries in a fresh directory. A full replay always runs the declaration
checks, including the axiom reports, even if it reuses every module.

The final `verify.log` records types, proof terms and transitive axiom
dependencies. The script checks the list of declarations and rejects
any axiom outside the three listed above. The [proof guide](#proof-guide)
matches the main declarations to the results in the paper.
Lower `--jobs` to limit memory use. Each Lean process uses two threads
by default.

## Standard Lake build and PDF

The standard Lake commands below provide a separate build path.
They write to the project build directory. The checks reported here
used the staged procedure above. We did not run a second full build
with the standard commands.

~~~sh
lake build
lake env lean checks/Verify.lean
~~~

The paper is a single file with its figure drawn in TikZ. To typeset
it with pdfLaTeX, run the following in the directory containing main.tex.

~~~sh
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
~~~

## Sources and licenses

The [preprint](https://hexagonmath.org/abs/2612.11439v2) and its
[archived PDF and LaTeX source](https://doi.org/10.5281/zenodo.25847478)
are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The project's own code is licensed under the [Apache License 2.0](LICENSE).
The [included dependencies](vendor/README.md) retain their original
notices and terms, including Apache 2.0, MIT and CC BY 4.0.
