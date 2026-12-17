# Sum-of-Squares Proof Size for Arbitrary Truth Tables

Jiachen Ren · Southwest Petroleum University, China

[ORCID](https://orcid.org/0009-0003-6606-5413)

From the extracted root, run the following command three times to typeset the article and resolve its cross-references.

    pdflatex -halt-on-error outputs/circuit-proof-size/circuit-proof-size.tex

The proof map in outputs/circuit-proof-size/README.md explains the unconditional near-exponential bound, the fast multiplication assumption for the sharper budget and the scope of the identity verification. Use Python 3.9 or later, Lean 4.12.0 and the corresponding built mathlib4 checkout.

    python -B -X utf8 outputs/circuit-proof-size/verify.py --lean /path/to/lean --mathlib /path/to/mathlib
