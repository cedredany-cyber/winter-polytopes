# Convex polytopes from edge lengths and normal cone masses

[Hexagon 2612.08003v1](https://hexagonmath.org/2612.08003v1) · [PDF](2612.08003v1.pdf) · [Source ZIP](2612.08003v1.zip) · [BibTeX](2612.08003v1.bib) · [SHA-256](SHA256-HEXAGON.txt)

The PDF and source archive reproduce the public Hexagon files. The [record](https://hexagonmath.org/2612.08003v1) documents AI use, human review and distribution terms (HEX 1.0). No additional licence is granted for these files. Run `sha256sum -c SHA256-HEXAGON.txt` from this directory to verify both files.

**Daniel Kanaan** · [ORCID 0009-0006-5641-1345](https://orcid.org/0009-0006-5641-1345) · [Français](README.fr.md)

This work answers [Martin Winter’s question on MathOverflow](https://mathoverflow.net/questions/466455). A graph isomorphism between convex three-dimensional polytopes that preserves corresponding edge lengths and angular defects extends to a Euclidean isometry. The general theorem uses normal cone probabilities in any finite dimension. The result establishes uniqueness for realizable data.

## Paper and citation

Kanaan, Daniel. *Convex polytopes from edge lengths and normal cone masses*. Manuscript dated 25 December 2026. [Hexagon 2612.08003v1](https://hexagonmath.org/2612.08003v1).

Please cite the paper when using the reconstruction theorem or the analytic estimates. For verification results, also specify the Lean supplement, version 1.0.0, its [SHA-256 digest](SHA256SUMS.txt) and any changes. See [CITATION.cff](CITATION.cff).

## Lean proof archive

Download [**Kanaan-Winter-Lean-v1.zip**](https://github.com/cedredany-cyber/winter-polytopes/releases/download/v1.0.0/Kanaan-Winter-Lean-v1.zip) from [release v1.0.0](https://github.com/cedredany-cyber/winter-polytopes/releases/tag/v1.0.0). The automatically generated source archives of this index do not contain the proofs. Compare the downloaded file with the digest on page 9 of the paper. Follow the [verification instructions](REPRODUCIBILITY.md) with Lean and Mathlib 4.36.0.

The recorded kernel replay covers 257 modules, 3,694 declarations and 66 named targets. Selected declarations are listed below.

| Result | Lean declaration |
| --- | --- |
| Reconstruction in three dimensions | `OMA.S_mo_466455.labelled` |
| Arbitrary finite dimensions | `WinterAppui.all_dimensions_affine` |
| Strict curvature criterion | `WinterC2.gram_continuous_second` |
| Uniform estimate for an inactive diagonal | `WinterTwin.lemma5` |
| Cost of shortening a diagonal | `WinterTwin.corollary6` |

## Contributions and terms

Daniel Kanaan selected the question and directed the project. OpenAI’s ChatGPT developed the mathematical arguments, drafted most of the paper, generated the formalization and verification scripts, and ran the checks. The recorded checks were part of the same AI-assisted research process. No independent peer review is claimed.

The original contributions in the proof archive are covered by its `LICENSE-KANAAN.txt` to the extent rights subsist. That permission covers private study and verification and excludes redistribution and model training. The adapted material from [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-466455.lean) retains its Apache 2.0 terms. See `THIRD-PARTY.md`, `NOTICE` and `Formal/LICENSE-OMA.txt` in the archive.

## More work by Daniel Kanaan

[Regular real embeddings of five minimally rigid graphs in three dimensions](https://hexagonmath.org/2612.05997v3) · [Guide on GitHub](https://github.com/cedredany-cyber/spatial-rigidity-v4) · [Graph proofs on Zenodo](https://doi.org/10.5281/zenodo.25529634)

[All preprints on Hexagon](https://hexagonmath.org/users/user_a40399c6-9101-4e17-8327-a3421d6d1769)
