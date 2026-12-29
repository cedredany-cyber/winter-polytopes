module
/- Lean module port of Daniel Kanaan, Winter supplement 1.0.0.
   Imports and visibility changed for Lean 4.36.0. Apache-2.0 provenance below is retained. -/
public import Formal.Group23
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

@[expose] public section

/- Adapted from lefttosolve2/open-math-agents, statements/mo-466455.lean,
   Git blob f05d99abaa60b8ff6b47c9acac3cb317d3905dbb, Apache-2.0.
   The imports are specialized. The definitions are unchanged.
   The theorem and its proof appear in WinterAngularFinal.lean. -/

/-!
# Rigidity of convex polyhedra from edge lengths and angular defects

Source: https://mathoverflow.net/questions/466455.

The labels are the distinct vertices of a full-dimensional convex hull.
A face is identified by the vertices in one supporting plane. The edges
are the two-vertex faces, and facets are the two-dimensional faces. At a
vertex of a facet, the only pair of neighbors in that facet gives its
interior angle. Angular defects and lengths are compared at the labels.
-/

namespace OMA.S_mo_466455

open scoped BigOperators

abbrev Space := EuclideanSpace ℝ (Fin 3)

def HasVertices {n : ℕ} (v : Fin n → Space) : Prop :=
  Function.Injective v ∧ (interior (convexHull ℝ (Set.range v))).Nonempty ∧
    (convexHull ℝ (Set.range v)).extremePoints ℝ = Set.range v

def Face {n : ℕ} (v : Fin n → Space) (F : Finset (Fin n)) : Prop :=
  ∃ (u : Space) (b : ℝ), u ≠ 0 ∧
    ∀ i, inner ℝ u (v i) ≤ b ∧ (i ∈ F ↔ inner ℝ u (v i) = b)

def Edge {n : ℕ} (v : Fin n → Space) (i j : Fin n) : Prop :=
  i ≠ j ∧ Face v {i, j}

def Facet {n : ℕ} (v : Fin n → Space) (F : Finset (Fin n)) : Prop :=
  Face v F ∧ Module.finrank ℝ (affineSpan ℝ (v '' (F : Set (Fin n)))).direction = 2

noncomputable def angularDefect {n : ℕ} (v : Fin n → Space) (i : Fin n) : ℝ := by
  classical
  exact 2 * Real.pi - ∑ F : Finset (Fin n),
    if i ∈ F ∧ Facet v F then
      ∑ j : Fin n, ∑ k : Fin n,
        if j < k ∧ j ∈ F ∧ k ∈ F ∧ Edge v i j ∧ Edge v i k then
          InnerProductGeometry.angle (v j - v i) (v k - v i)
        else 0
    else 0

#print axioms angularDefect
end OMA.S_mo_466455
