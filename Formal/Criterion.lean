module
/- Lean module port of Daniel Kanaan, Winter supplement 1.0.0.
   Imports and visibility changed for Lean 4.36.0. -/
public import Formal.Group29

@[expose] public section
open Set Filter Topology WinterDistances WinterSingular
noncomputable section
namespace WinterCriterion

variable {V : Type} [Fintype V] [Nonempty V] {α : V → ℝ}
    {G H : Matrix V V ℝ}

theorem flat (ha : ∀ i, 0 ≤ α i) (hs : ∑ i, α i = 1)
    (hG : G.PosSemidef) (hH : H.PosSemidef)
    (eq : cropped α (separation V G) = cropped α (separation V H))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    gramObjective α ((1-t) • G + t • H) = gramObjective α H := by
  let : Nonempty (Active α) := active_nonempty ha hs
  have hm := (convex_edm V) (sep_mem hG) (sep_mem hH)
    (sub_nonneg.mpr ht.2) ht.1 (by ring)
  simp only [gramObjective,Function.comp_apply,map_add,map_smul]
  rw [objective_active ha hs hm,objective_active ha hs (sep_mem hH),
      map_add,map_smul,map_smul,eq,← add_smul,sub_add_cancel,one_smul]

/-- At every interior point both derivatives exist, including in the flat
case. The vanishing test concerns the ordinary scalar second derivative. -/
theorem criterion (ha : ∀ i, 0 ≤ α i) (hs : ∑ i, α i = 1)
    (hG : G.PosSemidef) (hH : H.PosSemidef)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    let f := fun s : ℝ => gramObjective α ((1-s) • G + s • H)
    DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t ∧
    (deriv (deriv f) t = 0 ↔ cropped α (separation V G) = cropped α (separation V H)) ∧
    (deriv (deriv f) t < 0 ↔
      (1-t) * gramObjective α G + t * gramObjective α H < f t) := by
  intro f
  have hgap : (1-t) * gramObjective α G + t * gramObjective α H < f t ↔
      cropped α (separation V G) ≠ cropped α (separation V H) := by
    simpa only [f,gramObjective,Function.comp_apply,map_add,map_smul,smul_eq_mul] using
      (strict_gap ha hs (sep_mem hG) (sep_mem hH) (sub_pos.mpr ht.2) ht.1 (by ring))
  rw [hgap]
  by_cases e : cropped α (separation V G) = cropped α (separation V H)
  · let c : ℝ → ℝ := fun _ => gramObjective α H
    have hc : f =ᶠ[𝓝 t] c := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
      exact flat ha hs hG hH e ⟨hx.1.le,hx.2.le⟩
    have cd : DifferentiableAt ℝ c t := differentiableAt_const _
    have cdd : DifferentiableAt ℝ (deriv c) t := by simp [c]
    refine ⟨cd.congr_of_eventuallyEq hc, cdd.congr_of_eventuallyEq hc.deriv, ?_⟩
    rw [hc.deriv.deriv_eq]
    simp [c,e]
  · have hn := (covariance_iff ha hs hG hH ht).mpr e
    exact ⟨hn.1,hn.2.1,iff_of_false hn.2.2.ne e,iff_of_true hn.2.2 e⟩

#print axioms flat
#print axioms criterion
end WinterCriterion
