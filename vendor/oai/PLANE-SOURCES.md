# Sources for the spectral plane

The files listed in [PLANE-SOURCES.tsv](PLANE-SOURCES.tsv) come from [OpenAI math](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean), commit `0364b3e06d1c3b91010358658966a9ae79491f15`, distributed under the [Apache License 2.0](LICENSE). Both original and local module paths are relative to the directory containing `OAI`. The index gives the SHA-256 digests of both files and a description of the changes. Multiple original paths can correspond to one local file.

The selected sources prove the existence of a spectral price on the plane and supply related placement and book lemmas. The source of `OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane` is [EveryField.lean](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/LinearAlgebra/SpectralBooks/EveryField.lean#L66-L70). The statement and the proof of that theorem are unchanged in the Lean source. The local proof of the preceding non-tree lemma uses the first component of the upstream argument directly. The selected extracts omit the unrelated conclusions about tensor ranks. Two geometry files use lemmas extracted from `IndexedFillingValue`.

For Lean 4.35.0, groups of independent files under `BorderVNP` share an import list. Each constituent has its own section and a comment identifying the source module. Some sections are in separate files to allow independent checking. These files, and other files marked as modified, have the changes listed in the index. The other dependency directories carry their own source and license information.

The local files `OAI/Lean435OpenPrivate.lean` and `OAI/Lean435GroupedPrivate.lean` define commands for referring to private declarations in the selected upstream files. Each checks that its target exists and adds the corresponding alias to the current section's open declarations. These commands do not add mathematical declarations.

For this distribution the selected sources also use Lean 4.35.0 modules. The [dependency guide](../README.md) describes the visibility changes. The local digests in the index refer to these files.
