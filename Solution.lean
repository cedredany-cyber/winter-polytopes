module

public import Formal.Lean.WinterAngularFinal
public import Formal.Extension.WinterAppuiAffine

@[expose] public section
open Set
noncomputable section

namespace WinterReconstruction
open OMA.S_mo_466455 WinterEndpoint WinterAppui

variable {n : ℕ} {v w : Fin n → Space}

/-- At every 3D vertex the defect equals four pi times its Gaussian normal-cone mass. -/
theorem defect_probability (p : HasVertices v) (i : Fin n) :
    angularDefect v i = 4 * Real.pi * angle v i := by
  exact OMA.S_mo_466455.defect_probability p i

/-- The prescribed vertex correspondence extends to an ambient isometry in 3D. -/
theorem labelled (p : HasVertices v) (q : HasVertices w)
    (edges : ∀ i j, Edge v i j ↔ Edge w i j)
    (len : ∀ i j, Edge v i j → dist (v i) (v j) = dist (w i) (w j))
    (ang : ∀ i, angularDefect v i = angularDefect w i) :
    ∃ e : Space ≃ᵢ Space, (∀ i, e (v i) = w i) ∧
        e '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range w) := by
  exact OMA.S_mo_466455.labelled p q edges len ang

variable {V E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {P : V → E} {Q : V → F}
    [Nonempty V]

/-- Equality of the distance tables and uniqueness on the affine spans
for the prescribed labels in possibly different ambient dimensions. -/
theorem all_dimensions_affine [Fintype V] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [MeasurableSpace F]
    [BorelSpace F] [FiniteDimensional ℝ F]
    (iP : Function.Injective P) (iQ : Function.Injective Q)
    (eP : (convexHull ℝ (range P)).extremePoints ℝ = range P)
    (eQ : (convexHull ℝ (range Q)).extremePoints ℝ = range Q)
    (edges : ∀ i j, IsEdge P i j ↔ IsEdge Q i j)
    (len : ∀ i j, IsEdge P i j → dist (P i) (P j) = dist (Q i) (Q j))
    (ang : ∀ i, angle P i = angle Q i) :
    (∀ i j, dist (P i) (P j) = dist (Q i) (Q j)) ∧
    ∃! T : affineSpan ℝ (range P) ≃ᵃⁱ[ℝ] affineSpan ℝ (range Q),
      ∀ i, T (affinePt P i) = affinePt Q i := by
  exact ⟨(WinterReview.all_dimensions iP iQ eP eQ edges len ang).1,
         WinterAppui.all_dimensions_affine iP iQ eP eQ edges len ang⟩

end WinterReconstruction

#print axioms OMA.S_mo_466455.defect_probability
#print axioms OMA.S_mo_466455.labelled
#print axioms WinterReview.all_dimensions
#print axioms WinterAppui.all_dimensions_affine
#print axioms WinterReconstruction.defect_probability
#print axioms WinterReconstruction.labelled
#print axioms WinterReconstruction.all_dimensions_affine
