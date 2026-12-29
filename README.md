# Reconstruction of labelled convex polytopes

Lean formalization of the geometry in Daniel Kanaan, [Convex polytopes from edge lengths and normal cone masses](https://hexagonmath.org/2612.08003v1), 25 December 2026. The proof sources are adapted from [Lean supplement 1.0.0](https://github.com/cedredany-cyber/winter-polytopes/releases/tag/v1.0.0). The original ZIP has SHA-256 `b1e190bc77b6ac53bc232d87a9c736e3cba7e57d39691fb6797977882d256f01`.

## The compared statements

The input consists of two nonempty convex polytopes and a fixed bijection of their vertex sets. Indexing both lists by the same finite set encodes that bijection. Each list gives the extreme points of its convex hull exactly once. Edge incidence and lengths are compared label by label. The data are assumed to have realisations. Reflections are allowed.

| Declaration in WinterReconstruction | Content | Proof declarations |
| --- | --- | --- |
| `defect_probability` | For each vertex of a three-dimensional polytope with interior, two pi minus the sum of incident planar face angles is four pi times the Gaussian mass of its outer normal cone. | `OMA.S_mo_466455.defect_probability` |
| `labelled` | In Euclidean three-space equal corresponding defects, edge lengths and edge graphs imply an ambient isometry carrying every prescribed vertex to its image and the whole hull to the other hull. | `OMA.S_mo_466455.labelled` |
| `all_dimensions_affine` | In finite-dimensional real inner product spaces the same conclusion for all labelled distances follows from the edge data and equal corresponding Gaussian normal-cone masses. Exactly one affine isometry between the affine spans respects all labels. | First component of `WinterReview.all_dimensions`, then `WinterAppui.all_dimensions_affine` |

The ambient spaces in the last statement can have different dimensions. A singleton and a segment are allowed. A segment counts as its own edge. Each closed normal cone consists of directions whose linear functional attains a maximum at the vertex. Ties between two distinct vertices have Gaussian measure zero because they lie in a hyperplane. Projecting an ambient standard Gaussian onto the direction of the affine hull gives the standard Gaussian there. These facts explain the relation between the ambient closed-cone convention in Lean and the unique maximiser convention of the paper. Neither identification is a separate comparison target.

The three-dimensional declaration asserts existence. In the general declaration, uniqueness concerns the prescribed correspondence on the affine spans. A lower-dimensional span can admit several ambient extensions. The results leave open feasibility of arbitrary input data. They give no recovery procedure, unlabelled matching or orientation restriction.

## Why the question matters

[Martin Winter's question](https://mathoverflow.net/questions/466455) asks how much data recover a convex polyhedron. With triangular faces, three edge lengths determine each face, allowing one to apply classical Cauchy rigidity. A polygonal face generally needs diagonals as well. The argument here recovers all diagonals from scalar masses at the vertices. This distinction matters for convex geometers and researchers in polyhedral rigidity. [Winter's earlier metric comparison](https://doi.org/10.1093/imrn/rnad298), Theorem 4.7 and Corollary 4.14, treats additional radial conditions and the inscribed case. The present correspondence is fixed throughout.

The proof passes from the angular defect to normal-cone probabilities. The Lean proof of this identity uses mean counts and cone counts. To recover distances the proof compares optimal Gaussian assignments with the same prescribed masses. Positive interfaces at the two endpoints correspond to edges. The edge data give matching supporting inequalities and strictness forces all squared distances to agree. The graph of the correspondence then gives an affine isometry, determined by the spanning labels. The article and the formalisation use different intermediate arguments. The analytic curvature theorem, detection and uniform estimates, and the separate conditional opening argument in the original supplement are outside this comparison.

## Provenance and checks

Daniel Kanaan selected the question and directed the project. OpenAI ChatGPT developed the arguments, drafted most of the manuscript, produced the original Lean development and verification scripts, and ran project checks. OpenAI Codex prepared the module port, the standalone challenge, proof wrappers and configuration. No independent review or priority claim is implied. The full original supplement reports a replay of 257 modules. This selection uses the 215 input files required by the geometrical targets. Some files are grouped into separate Lean sections. Imports, visibility and headers have been adjusted. The port qualifies six uses of `WinterVolume.Frequencies.multiplier` to distinguish a second function named `multiplier` visible after grouping, four in WinterNeumannCube and two in WinterPolyFields. The correspondence of original and ported files appears in `SOURCE-MAP.tsv`.

`Challenge.lean` imports only Mathlib modules. Its three intentional proof holes state the comparison targets. `Solution.lean` and the proof closure implement them. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. The toolchain is Lean and Mathlib v4.36.0. Standard build commands are `lake build Challenge Solution` and `lake env lean Solution.lean` for the axiom reports. Compilation alone does not establish a successful Comparator run or a registry decision.

## Licence for the port

© 2026 Daniel Kanaan. His original contributions to the source code and documentation of this port on the `palomar` branch are licensed under [CC BY-NC-SA 4.0](LICENSE). Credit Daniel Kanaan, cite the source, identify your changes, respect the noncommercial restriction and distribute adaptations under the same licence. The Hexagon paper and the original release keep their respective terms. Lean, Mathlib and third-party material retain their own licences.

The adapted Open Math Agents portions of WinterAngularData, WinterAngularFinal, WinterConformity and the corresponding definitions in Challenge.lean remain under [Apache-2.0](Formal/LICENSE-OMA.txt). See [third-party credits](THIRD-PARTY.md), [NOTICE](NOTICE) and the source headers. The original Open Math Agents statement requires hull congruence. The new labelled conclusion preserves the vertex correspondence. This port contains no upstream reductions. The [original release terms](docs/original-release/LICENSE-KANAAN.txt) are retained for historical reference and impose no additional conditions on the new grant for this port.
