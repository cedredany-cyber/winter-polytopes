module
/- Daniel Kanaan, Winter Lean supplement 1.0.0. Lean module port.
   Files grouped in sections. Imports and visibility adapted for Lean 4.36.0. -/
public import Formal.Group25

@[expose] public section

/- Source file Formal/Lean/WinterFaceIntegral.lean -/
section
open Set MeasureTheory ProbabilityTheory Filter Topology Submodule WinterBridge WinterEndpoint
  OMA.S_mo_466455
open scoped RealInnerProductSpace
noncomputable section
namespace WinterCross
set_option maxHeartbeats 1300000
variable {n : ℕ} {P : Fin n → E} {i j k : Fin n} {a : Fin n → E} {h x : E}
  {F : Finset (Fin n)}

open scoped Classical
local notation "μ" => stdGaussian E

lemma opp_measurable (u v : E) : MeasurableSet (opp u v) :=
  measurableSet_lt (by fun_prop) measurable_const

lemma hits_integrable (u v : E) : Integrable (hits u v) μ :=
  (integrable_const (1:ℝ)).indicator (opp_measurable u v)

lemma hits_angle {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    (∫ x, hits u v x ∂μ) = InnerProductGeometry.angle u v / Real.pi := by
  change (∫ x, (opp u v).indicator 1 x ∂μ) = _
  rw [integral_indicator_one (opp_measurable _ _)]
  exact WinterGauss.opposite hu hv

lemma term_integrable (P : Fin n → E) (i : Fin n) (F : Finset (Fin n)) (j k : Fin n) :
    Integrable (fun x => if corner P i F j k then hits (ray P i j) (ray P i k) x else 0) μ := by
  by_cases hh : corner P i F j k
  · simp only [ite_eq_left hh]
    exact hits_integrable _ _
  · simp only [ite_eq_right hh]
    exact integrable_zero _ _ _

lemma term_angle (p : HasVertices P) (i : Fin n) (F : Finset (Fin n)) (j k : Fin n) :
    (∫ x, (if corner P i F j k then hits (ray P i j) (ray P i k) x else 0) ∂μ) =
      (if corner P i F j k then InnerProductGeometry.angle (ray P i j) (ray P i k) else 0)
      / Real.pi := by
  by_cases hh : corner P i F j k
  · simp only [ite_eq_left hh]
    exact hits_angle (sub_ne_zero.mpr (p.1.ne hh.2.2.2.1.1.symm))
      (sub_ne_zero.mpr (p.1.ne hh.2.2.2.2.1.symm))
  · simp [hh]

theorem face_integrable (P : Fin n → E) (i : Fin n) (F : Finset (Fin n)) :
    Integrable (crossings P i F) μ := by
  by_cases hf : i ∈ F ∧ Facet P F
  · unfold crossings perFace
    simp only [ite_eq_left hf]
    exact integrable_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ =>
      term_integrable P i F j k)
  · unfold crossings perFace
    simp only [ite_eq_right hf]
    exact integrable_zero _ _ _

theorem face_angle (p : HasVertices P) (i : Fin n) (F : Finset (Fin n)) :
    (∫ x, crossings P i F x ∂μ) =
      perFace P i F InnerProductGeometry.angle / Real.pi := by
  by_cases hf : i ∈ F ∧ Facet P F
  · simp only [crossings,perFace,ite_eq_left hf]
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ =>
      term_integrable P i F j k),Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ (fun k _ => term_integrable P i F j k),Finset.sum_div]
    exact Finset.sum_congr rfl (fun k _ => term_angle p i F j k)
  · simp [crossings,perFace,hf]

theorem mean_count (p : HasVertices P) (i : Fin n) :
    (∫ x, total P i x ∂μ) =
      (2 * Real.pi - angularDefect P i) / Real.pi := by
  unfold total angularDefect
  rw [sub_sub_cancel,integral_finsetSum _ (fun F _ => face_integrable P i F),Finset.sum_div]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [face_angle p i F]
  congr 1
  unfold perFace
  split
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    unfold corner ray
    split <;> simp_all
  · rfl

#print axioms hits_angle
#print axioms face_angle
#print axioms mean_count
end WinterCross
end
end

/- Source file Formal/Lean/WinterConeCount.lean -/
section
open Set MeasureTheory ProbabilityTheory Filter Topology Submodule WinterBridge WinterEndpoint
  OMA.S_mo_466455
open scoped RealInnerProductSpace
noncomputable section
namespace WinterCross
set_option maxHeartbeats 1300000
variable {n : ℕ} {P : Fin n → E} {i j k : Fin n} {a : Fin n → E} {h x : E}
  {F : Finset (Fin n)}

local notation "μ" => stdGaussian E
theorem generic_ae (p : HasVertices P) (i : Fin n) : ∀ᵐ x ∂μ, generic (ray P i) i x := by
  apply ae_all_iff.mpr
  intro j
  by_cases ji : j = i
  · simp [ji]
  have ne : ray P i j ≠ 0 := sub_ne_zero.mpr (p.1.ne ji)
  filter_upwards [WinterGauss.avoid ne] with x hx
  intro _
  rwa [real_inner_comm]

lemma won_meas (P : Fin n → E) (i : Fin n) : MeasurableSet (normalCone (poly P) (P i)) := by
  have : Nonempty (Fin n) := ⟨i⟩
  rw [normal_domain]
  exact WinterWinner.meas _ _ _

lemma won_int (P : Fin n → E) (i : Fin n) : Integrable (won P i) μ :=
  (integrable_const (1:ℝ)).indicator (won_meas P i)

lemma won_prob (P : Fin n → E) (i : Fin n) :
    (∫ x, won P i x ∂μ) = angle P i := integral_indicator_one (won_meas P i)

theorem cone_count (p : HasVertices P) (i : Fin n) :
    (∫ x, total P i x ∂μ) = 2 * (1 - angle P i - angle P i) := by
  obtain ⟨h,r⟩ := rays p i
  let L : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have mp : MeasurePreserving L μ μ := ⟨L.continuous.measurable,stdGaussian_map L⟩
  have rev : Integrable (fun x => won P i (-x)) μ :=
    mp.integrable_comp_of_integrable (won_int P i)
  have mv : (∫ x, won P i (-x) ∂μ) = angle P i := by
    change (∫ x, won P i (L x) ∂μ) = _
    rw [←integral_map mp.measurable.aemeasurable (by
      rw [mp.map_eq];exact (won_int P i).aestronglyMeasurable),mp.map_eq,won_prob]
  have xe : ∀ᵐ x ∂μ, x ≠ 0 := by
    obtain ⟨u,hu⟩ := exists_ne (0:E)
    filter_upwards [WinterGauss.avoid hu] with x hx
    rintro rfl
    simp at hx
  have eq : total P i =ᵐ[μ] fun x => 2 * (1 - won P i x - won P i (-x)) := by
    filter_upwards [generic_ae p i,xe] with x generic nz
    exact pointwise r generic nz
  have ig : Integrable (fun x => 1 - won P i x) μ :=
    (integrable_const _).sub (won_int P i)
  rw [integral_congr_ae eq,integral_const_mul,integral_sub ig rev,
    integral_sub (integrable_const _) (won_int P i),mv,won_prob]
  simp

#print axioms generic_ae
#print axioms won_prob
#print axioms cone_count
end WinterCross
end
end
