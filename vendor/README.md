# Sources of the proof dependencies

The Lean files in this directory and the proof of the paper use the
same Lean 4.35.0 toolchain and the same mathlib revision. Run
`sha256sum -c SHA256SUMS` in this directory to check the files.

## Lean modules

In this distribution the OAI and FixedPointTheorems files use
`module`, public imports and exposed public definitions. This preserves
the definitions that later files unfold. In the OAI files that access
private helpers, Lean's `backward.privateInPublic` compatibility option
keeps those helpers available under their original private names.
The corresponding visibility warnings are disabled locally.
Files that extend the Lean elaborator use explicit meta imports.
In the grouped proofs, `compiler.relaxedMetaCheck` allows elaborators
to call local helper definitions in the same file. These settings
affect visibility and compilation. The mathematical statements and
proofs are retained. The license notices and original source revisions
below apply to the adapted files.

## The restriction order and spectral points

The eight files in `SpechtRankExponents/Duality` are unchanged copies
from `ixixi/specht-rank-exponents`, revision
`da2c53db8093d19b63ad03ba98c715d0a6dda280`. Only the comparison
theorem, its prerequisites and the conversion to finite arrays are
included. They import this project's `SpechtRankSeparation.Spectral`.

## Matrix multiplication

The files under `oai/OAI` for the square exponent are the 511 modules
needed by `OAI.LinearAlgebra.MatrixExponent.FieldFormula` and
`OAI.LinearAlgebra.MatrixExponent.RankCriterion` at
[openai/math, revision 0364b3e0](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean).
They are distributed under the [Apache License 2.0](oai/LICENSE).
The source toolchain was Lean 4.34.1. Six proof files in
`OAI/LinearAlgebra/MatrixExponent` contain local changes for Lean 4.35.0.

* `Lookup/Scan.lean` removes two tactics after a conversion that now closes its goal.
* `Coloring/Run.lean` raises the local heartbeat limit for `run_cheap`.
* `Assembly/FreezeInput/Retain.lean` raises the local heartbeat limit for `local_read`.
* `Routing/Control/Keys.lean` uses the implicit endpoints of `ULift.ext`.
* `Sphere/Print/Children/Traces.lean` and `Sphere/Debit/Legs.lean` import
  `Batteries.Tactic.OpenPrivate` explicitly to enable the existing
  `open private` commands.

The statements of the imported results are unchanged. The files now use Lean modules. The main project imports the
lower bound and the criterion for a finite decomposition directly.

## Balanced partitions

The placement and reflection arguments use the imports described in
[the spectral geometry sources](oai/PLANE-SOURCES.md),
[the fixed point theorem sources](fixed-point-theorems/PLANE-SOURCES.md)
and [Lemmata.FockCircuits](lemmata/PLANE-SOURCES.md).
These indexes give original and local file digests and list proof
changes, including the subdivision of large imports. The shared
matrix multiplication prerequisites occur only once.


The shared sources include two more entry points for spectral geometry.
Together they use eight modules outside the import closure of this
paper. They were compiled separately with the other geometry files.
To check them from source, run the following commands from the project
root after the main replay.

~~~sh
lake env python3 checks/replay.py ../specht-replay --target OAI.LinearAlgebra.SpectralBooks.SpectralBookTheorem
lake env python3 checks/replay.py ../specht-replay --target OAI.LinearAlgebra.SpectralBooks.PlacedLabelCopy
~~~

The two extra commands in `OAI/Lean435OpenPrivate.lean` and
`OAI/Lean435GroupedPrivate.lean` resolve private names in the Lean
4.35.0 port of the imports for the plane theorem. The rows in
[PLANE-SOURCES.tsv](oai/PLANE-SOURCES.tsv) identify the sources of
each grouped file. The included non-tree metric argument is the part
of `SpectralBooks.EveryField` needed here. Its application over the
complex numbers supplies the hypothesis of `Sites.liuSites_of_nonTree`.

The selected FixedPointTheorems files retain their [MIT
license](fixed-point-theorems/LICENSE). The Lemmata files are from
Kirill Khoruzhii's *Crossing Decomposition for Subquadratic
Noncommutative Circuits*, under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
See the [attribution and changes](lemmata/PLANE-SOURCES.md).
