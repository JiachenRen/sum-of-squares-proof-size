# Sum-of-Squares Proof Size for Arbitrary Truth Tables

[**Jiachen Ren**](https://orcid.org/0009-0003-6606-5413) · Southwest Petroleum University, China · 2026

[Read the paper (PDF)](https://zenodo.org/records/25239352/files/circuit-proof-size.pdf?download=1) · [Zenodo DOI 10.5281/zenodo.25239352](https://doi.org/10.5281/zenodo.25239352) · [Download v1.0.0](https://github.com/JiachenRen/sum-of-squares-proof-size/releases/tag/v1.0.0) · [BibTeX](CITATION.bib)

A truth table and a gate budget determine equations for a circuit that fits the table. The paper gives a lower bound on the number of monomials needed in a sum-of-squares refutation, uniformly over the choice of truth table.

> [!IMPORTANT]
> **Citation required.** If you use this work in research, a publication, a presentation or software, you must cite **Jiachen Ren** and link the [Zenodo DOI](https://doi.org/10.5281/zenodo.25239352). Use [BibTeX](CITATION.bib) or GitHub’s **Cite this repository** button.

## Reading the proof

[Main theorem](supplement/outputs/circuit-proof-size/circuit-proof-size.tex#L122) · [Manuscript source](supplement/outputs/circuit-proof-size/circuit-proof-size.tex) · [Supplement guide](supplement/README.md) · [Verification log](supplement/outputs/circuit-proof-size/verification.txt)

The [proof guide](supplement/outputs/circuit-proof-size/README.md) separates the unconditional near-exponential bound from the sharper budget that assumes `FastProduct`. Start with the table of hypotheses before interpreting the main theorem.

## Reproduce the checks

For the Lean proofs, use Python 3.9 or later, Lean 4.12.0 and a built [Mathlib v4.12.0](https://github.com/leanprover-community/mathlib4/tree/v4.12.0). To prepare Mathlib, run `lake exe cache get` in a checkout of that tag. From the repository root, replace the two paths below with absolute paths to the Lean executable and the Mathlib directory.

```sh
python -B -X utf8 supplement/outputs/circuit-proof-size/verify.py --lean /path/to/lean --mathlib /path/to/mathlib4
```

The [verification driver](supplement/outputs/circuit-proof-size/verify.py) compiles the local modules and replays their proofs. Look for the following line in the output.

```text
Kernel replay passed for 625 theorems from 40 local modules.
```

## Verify the archive

The [release](https://github.com/JiachenRen/sum-of-squares-proof-size/releases/tag/v1.0.0) includes the original Zenodo PDF and ZIP. All 46 files in [supplement/](supplement/) retain their archived paths and bytes. GitHub’s generated source archives also include the repository documentation.

Run `python -B scripts/verify.py` from the repository root to download both files from Zenodo, check their SHA-256 digests and compare every ZIP member with the checkout. The script writes no files. For an offline check, place `circuit-proof-size.pdf` and `circuit-proof-size-supplement.zip` in one directory and run `python -B scripts/verify.py --from-dir PATH` with that directory.

## Credit and licensing

Jiachen Ren (2026). *Sum-of-Squares Proof Size for Arbitrary Truth Tables*. Zenodo, preprint. [https://doi.org/10.5281/zenodo.25239352](https://doi.org/10.5281/zenodo.25239352) · [Citation metadata](CITATION.cff)

The author supplied the main mathematical ideas. AI assisted with proofs, literature review, writing and computational checks.

The author’s text is licensed under [CC BY 4.0](LICENSE-CC-BY). When sharing it, credit Jiachen Ren, link the [source](https://doi.org/10.5281/zenodo.25239352) and [license](https://creativecommons.org/licenses/by/4.0/), and indicate changes. The author’s code is licensed under the [Apache License 2.0](LICENSE). Retain applicable [notices](NOTICE) when redistributing it. Third-party material retains its own terms. The scholarly citation policy leaves the license terms unchanged.
