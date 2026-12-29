module
/- Lean module port of Daniel Kanaan, Winter supplement 1.0.0.
   Imports and visibility changed for Lean 4.36.0. Apache-2.0 provenance below is retained. -/
public import Formal.Group26

@[expose] public section
/- The main statement below is the original type in statements/mo-466455.lean
   at Git blob f05d99abaa60b8ff6b47c9acac3cb317d3905dbb, Apache-2.0.
   The proof and the stronger, label-preserving statement are new to this file. -/
namespace OMA.S_mo_466455
open WinterEndpoint WinterBridge WinterCross
noncomputable section
set_option maxHeartbeats 1300000
variable {n : ℕ} {v w : Fin n → Space}

theorem defect_probability (p : HasVertices v) (i : Fin n) :
    angularDefect v i = 4 * Real.pi * angle v i := by
  have key := (mean_count p i).symm.trans (cone_count p i)
  have he := (div_eq_iff Real.pi_pos.ne').mp key
  linarith

theorem labelled (p : HasVertices v) (q : HasVertices w)
    (edges : ∀ i j, Edge v i j ↔ Edge w i j)
    (len : ∀ i j, Edge v i j → dist (v i) (v j) = dist (w i) (w j))
    (ang : ∀ i, angularDefect v i = angularDefect w i) :
    ∃ e : Space ≃ᵢ Space, (∀ i, e (v i) = w i) ∧
        e '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range w) := by
  have eq (i) : angle v i = angle w i := by
    have d := ang i
    rw [defect_probability p,defect_probability q] at d
    exact mul_left_cancel₀ (by positivity : 4 * Real.pi ≠ 0) d
  exact solid_rigidity (by simp [Space]) (P:=v) (Q:=w) p q
    (fun i j => edge_face.symm.trans ((edges i j).trans edge_face))
    (fun i j a => len i j (edge_face.mpr a)) eq

theorem main :
    ∀ (n : ℕ) (v w : Fin n → Space), HasVertices v → HasVertices w →
      (∀ i j, Edge v i j ↔ Edge w i j) →
      (∀ i j, Edge v i j → dist (v i) (v j) = dist (w i) (w j)) →
      (∀ i, angularDefect v i = angularDefect w i) →
      ∃ e : Space ≃ᵢ Space, e '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range w) := by
  intro n v w p q edges lengths defects
  obtain ⟨e,_,h⟩ := labelled p q edges lengths defects
  exact ⟨e,h⟩

#print axioms defect_probability
#print axioms labelled
#print axioms main
end
end OMA.S_mo_466455
