module
/- Daniel Kanaan, Winter Lean supplement 1.0.0. Lean module port.
   Files grouped in sections. Imports and visibility adapted for Lean 4.36.0. -/
public import Formal.Lean.WinterAngularData
public import Formal.Group23
public import Formal.Group09
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/- Source file Formal/Lean/WinterFromHull.lean -/
section
open Set MeasureTheory ProbabilityTheory Filter Topology Submodule WinterBridge WinterEndpoint
  OMA.S_mo_466455
open scoped RealInnerProductSpace
noncomputable section
namespace WinterCross
set_option maxHeartbeats 1300000
variable {n : ℕ} {P : Fin n → E} {i j k : Fin n} {a : Fin n → E} {h x : E}
  {F : Finset (Fin n)}

def ray (P : Fin n → E) (i j : Fin n) := P j - P i

lemma spans (p : HasVertices P) (i : Fin n) (u : E)
    (hu : ∀ j, ⟪u,ray P i j⟫ = 0) : u = 0 := by
  obtain ⟨y,hy⟩ := p.2.1
  have sub : poly P ⊆ {z | ⟪u,z⟫ = ⟪u,P i⟫} := by
    refine convexHull_min ?_ (convex_hyperplane (innerSL ℝ u).toLinearMap.isLinear _)
    rintro _ ⟨j,rfl⟩
    exact sub_eq_zero.mp (by rw [← inner_sub_right];exact hu j)
  have he : ⟪u,y⟫ = ⟪u,P i⟫ := sub (interior_subset hy)
  have ev : ∀ᶠ t : ℝ in 𝓝 0, y + t • u ∈ poly P := by
    have hc : Continuous (fun t : ℝ => y + t • u) := by fun_prop
    apply hc.continuousAt.eventually
    simp only [zero_smul, add_zero]
    exact mem_interior_iff_mem_nhds.mp hy
  obtain ⟨t,ht,ht'⟩ := ((ev.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    (eventually_mem_nhdsWithin)).exists
  have eq : ⟪u,y+t • u⟫ = ⟪u,P i⟫ := sub ht
  rw [inner_add_right,real_inner_smul_right,he,add_eq_left] at eq
  exact inner_self_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (ne_of_gt ht'))

theorem rays (p : HasVertices P) (i : Fin n) : ∃ h, Rays (ray P i) i h := by
  have v := vertices_of_extreme p.2.2 p.1
  obtain ⟨x,hx⟩ := v i
  refine ⟨-x,sub_self _,?_,fun _ _ ij ki kj => v.transverse ij ki kj,spans p i⟩
  intro j ji
  rw [ray,inner_neg_left,real_inner_comm,inner_sub_left]
  exact neg_pos.mpr (sub_neg.mpr (hx j ji))

lemma supp_iff : supp (ray P i) F ↔ i ∈ F ∧ Face P F := by
  constructor
  · rintro ⟨u,hu,hs⟩
    refine ⟨(hs i).2.mpr (by simp [ray]),u,⟪u,P i⟫,hu,fun j => ?_⟩
    simpa only [ray,inner_sub_right,sub_nonpos,sub_eq_zero] using hs j
  · rintro ⟨hi,u,b,hu,hb⟩
    refine ⟨u,hu,fun j => ?_⟩
    rw [ray,inner_sub_right,(hb i).2.mp hi,sub_nonpos,sub_eq_zero]
    exact hb j

theorem near_iff : near (ray P i) i j ↔ Edge P i j := by
  simp [near,supp_iff,Edge]

theorem edge_face : Edge P i j ↔ faceEdge P i j := by
  simp only [Edge,Face,Finset.mem_insert,Finset.mem_singleton,faceEdge]

#print axioms spans
#print axioms rays
#print axioms supp_iff
#print axioms near_iff
#print axioms edge_face
end WinterCross
end
end

/- Source file Formal/Lean/WinterFacetRank.lean -/
section
open Set MeasureTheory ProbabilityTheory Filter Topology Submodule WinterBridge WinterEndpoint
  OMA.S_mo_466455
open scoped RealInnerProductSpace
noncomputable section
namespace WinterCross
set_option maxHeartbeats 1300000
variable {n : ℕ} {P : Fin n → E} {i j k : Fin n} {a : Fin n → E} {h x : E}
  {F : Finset (Fin n)}

lemma dim_two (r : Rays a i h) (s : supp a F) (m : mixed a x F) :
    Module.finrank ℝ (span ℝ (a '' (F : Set (Fin n)))) = 2 := by
  obtain ⟨u,hu,hu'⟩ := s
  obtain ⟨⟨j,hj,hj'⟩,k,hk,hk'⟩ := m
  have ji : j ≠ i := by rintro rfl;simp [r.center] at hj'
  have ki : k ≠ i := by rintro rfl;simp [r.center] at hk'
  have kj : k ≠ j := by rintro rfl;linarith
  have a0 : a j ≠ 0 := by intro e;simp [e] at hj'
  let A := span ℝ (a '' (F : Set (Fin n)))
  have small : (ℝ ∙ a j) < A := by
    refine lt_of_le_not_ge (Submodule.span_le.mpr ?_) ?_
    · rintro w (hw : w ∈ ({a j} : Set E))
      rw [Set.mem_singleton_iff.mp hw]
      exact subset_span ⟨j,hj,rfl⟩
    · exact fun H => r.separate j k ji.symm ki kj (H (subset_span ⟨k,hk,rfl⟩))
  have big : A ≤ (ℝ ∙ u)ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,hl,rfl⟩
    exact mem_orthogonal_singleton_iff_inner_right.mpr ((hu' l).2.mp hl)
  have lower := Submodule.finrank_lt_finrank_of_lt small
  have upper := Submodule.finrank_mono big
  have dim := (ℝ ∙ u).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hu,show Module.finrank ℝ E = 3 by simp [E]] at dim
  rw [finrank_span_singleton a0] at lower
  change Module.finrank ℝ A = 2
  omega

theorem facet_iff (r : Rays (ray P i) i h) (m : mixed (ray P i) x F) :
    (i ∈ F ∧ Facet P F) ↔ supp (ray P i) F := by
  refine ⟨fun z => supp_iff.mpr ⟨z.1,z.2.1⟩,fun s => ?_⟩
  have hi := (supp_iff.mp s).1
  refine ⟨hi,(supp_iff.mp s).2,?_⟩
  have inside : P i ∈ P '' (F : Set (Fin n)) := ⟨i,hi,rfl⟩
  rw [direction_affineSpan,vectorSpan_eq_span_vsub_set_right ℝ inside,image_image]
  exact dim_two r s m

#print axioms dim_two
#print axioms facet_iff
end WinterCross
end
end

/- Source file Formal/Lean/WinterFaceCount.lean -/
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
def opp (u v : E) := {y : E | ⟪u,y⟫ * ⟪v,y⟫ < 0}
def hits (u v : E) := (opp u v).indicator (fun _ => (1:ℝ))
def corner (P : Fin n → E) (i : Fin n) (F : Finset (Fin n)) (j k : Fin n) :=
  j < k ∧ j ∈ F ∧ k ∈ F ∧ Edge P i j ∧ Edge P i k

def perFace (P : Fin n → E) (i : Fin n) (F : Finset (Fin n)) (f : E → E → ℝ) :=
  if i ∈ F ∧ Facet P F then
    ∑ j, ∑ k, if corner P i F j k then f (ray P i j) (ray P i k) else 0
  else 0

def crossings (P : Fin n → E) (i : Fin n) (F : Finset (Fin n)) (x : E) :=
  perFace P i F (fun u v => hits u v x)

lemma hits_eq {u v x : E} (s : ⟪x,u⟫ * ⟪x,v⟫ < 0) : hits u v x = 1 :=
  indicator_of_mem (by simpa only [opp, Set.mem_ofPred,real_inner_comm x] using s :
    x ∈ opp u v) _

lemma hits_zero (ha : j ∈ F) (hb : k ∈ F) (m : ¬ mixed a x F) :
    hits (a j) (a k) x = 0 := by
  apply indicator_of_notMem
  intro t
  change ⟪a j,x⟫ * ⟪a k,x⟫ < 0 at t
  rw [real_inner_comm x (a j),real_inner_comm x (a k)] at t
  rcases mul_neg_iff.mp t with p|p
  · exact m ⟨⟨k,hb,p.2⟩,j,ha,p.1⟩
  · exact m ⟨⟨j,ha,p.1⟩,k,hb,p.2⟩

lemma no_cut (m : ¬ mixed (ray P i) x F) : crossings P i F x = 0 := by
  unfold crossings perFace
  split
  · refine Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun k _ => ?_))
    split
    · next z => exact hits_zero z.2.1 z.2.2.1 m
    · rfl
  · rfl

lemma one_corner (fc : i ∈ F ∧ Facet P F) (jk : j < k)
    (s : ⟪x,ray P i j⟫ * ⟪x,ray P i k⟫ < 0)
    (only : ∀ l, (l ∈ F ∧ near (ray P i) i l) ↔ l = j ∨ l = k) :
    crossings P i F x = 1 := by
  have E' (u v) : corner P i F u v ↔ u = j ∧ v = k := by
    simp_rw [near_iff] at only
    constructor
    · rintro ⟨uv,hu,hv,eu,ev⟩
      rcases (only u).mp ⟨hu,eu⟩ with rfl|rfl <;>
        rcases (only v).mp ⟨hv,ev⟩ with rfl|rfl <;> omega
    · rintro ⟨rfl,rfl⟩
      have l := (only u).mpr (.inl rfl)
      have r := (only v).mpr (.inr rfl)
      exact ⟨jk,l.1,r.1,l.2,r.2⟩
  unfold crossings perFace
  rw [ite_eq_left fc]
  simp_rw [E',ite_and]
  simp [Finset.sum_ite_irrel,hits_eq s]

#print axioms no_cut
#print axioms one_corner
end WinterCross
end
end

/- Source file Formal/Lean/WinterSectionBasis.lean -/
section

open Set Submodule Module
open scoped RealInnerProductSpace
noncomputable section
namespace WinterCross
set_option maxHeartbeats 850000

variable {n : ℕ} {a : Fin n → E} {i : Fin n} {h x u v : E}

/-- A supporting functional touching generators on both sides.
We allow zero here in order to formulate uniqueness modulo the two fixed directions. -/
structure Touch (a : Fin n → E) (x u : E) : Prop where
  bound : ∀ j, ⟪u,a j⟫ ≤ 0
  negative : ∃ j, ⟪x,a j⟫ < 0 ∧ ⟪u,a j⟫ = 0
  positive : ∃ j, 0 < ⟪x,a j⟫ ∧ ⟪u,a j⟫ = 0

theorem touch_zero (m : mixed a x Finset.univ) : Touch a x 0 := by
  obtain ⟨⟨j,_,hj⟩,⟨k,_,hk⟩⟩ := m
  exact ⟨fun _ => by simp, ⟨j,hj,by simp⟩, ⟨k,hk,by simp⟩⟩

theorem Touch.scale (hu : Touch a x u) {t : ℝ} (ht : 0 ≤ t) : Touch a x (t • u) := by
  obtain ⟨j,hj,ej⟩ := hu.negative
  obtain ⟨k,hk,ek⟩ := hu.positive
  refine ⟨fun l => ?_, ⟨j,hj,?_⟩, ⟨k,hk,?_⟩⟩
  · rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos ht (hu.bound l)
  · rw [real_inner_smul_left, ej, mul_zero]
  · rw [real_inner_smul_left, ek, mul_zero]

/-- Comparison at two contact points of opposite signs. -/
theorem Touch.compare (r : Rays a i h) (hu : Touch a x u) (hv : Touch a x v)
    {A B : ℝ} (d : A • h + B • x = u - v) : 0 < A ∨ A = 0 ∧ B = 0 := by
  have cmp (j : Fin n) (eq : ⟪u,a j⟫ = 0) : 0 ≤ A * ⟪h,a j⟫ + B * ⟪x,a j⟫ := by
    have le : 0 ≤ ⟪u-v,a j⟫ := by
      rw [inner_sub_left,eq,zero_sub]
      exact neg_nonneg.mpr (hv.bound j)
    rwa [←d,inner_add_left,real_inner_smul_left,real_inner_smul_left] at le
  obtain ⟨j,hj,ej⟩ := hu.negative
  obtain ⟨k,hk,ek⟩ := hu.positive
  have pj := r.pos j (by rintro rfl; simp [r.center] at hj)
  have pk := r.pos k (by rintro rfl; simp [r.center] at hk)
  rcases lt_or_ge 0 A with t | t
  · exact Or.inl t
  have b : B = 0 := le_antisymm
    (by by_contra! p
        linarith [cmp j ej,mul_nonpos_of_nonpos_of_nonneg t pj.le,mul_neg_of_pos_of_neg p hj])
    (by by_contra! p
        linarith [cmp k ek,mul_nonpos_of_nonpos_of_nonneg t pk.le,mul_neg_of_neg_of_pos p hk])
  right
  refine ⟨le_antisymm t ?_, b⟩
  by_contra! neg
  have d₀ := cmp j ej
  rw [b,zero_mul,add_zero] at d₀
  exact (mul_neg_of_neg_of_pos neg pj).not_ge d₀

theorem Touch.unique_mod (r : Rays a i h) (hu : Touch a x u) (hv : Touch a x v)
    (diff : u-v ∈ span ℝ ({h,x} : Set E)) : u = v := by
  obtain ⟨A,B,d⟩ := mem_span_pair.mp diff
  have rev : -A • h + -B • x = v - u := by
    rw [neg_smul,neg_smul,←neg_add,d,neg_sub]
  rcases hu.compare r hv d with pos | ⟨rfl,rfl⟩
  · rcases hv.compare r hu rev with neg | ⟨eq,_⟩ <;> linarith
  · rw [zero_smul,zero_smul,add_zero] at d
    exact sub_eq_zero.mp d.symm

theorem normals_independent (r : Rays a i h) (m : mixed a x Finset.univ) :
    LinearIndependent ℝ ![h,x] := by
  apply LinearIndependent.pair_iff.mpr
  intro s t e
  have z := touch_zero m
  have d : s • h + t • x = (0:E) - 0 := by rw [e,sub_zero]
  have rev : -s • h + -t • x = (0:E) - 0 := by
    rw [neg_smul,neg_smul,←neg_add,e,neg_zero,sub_zero]
  rcases z.compare r z d with pos | eq
  · rcases z.compare r z rev with neg | ⟨q,_⟩ <;> linarith
  · exact eq

theorem transverse_axis (r : Rays a i h) (m : mixed a x Finset.univ) :
    ∃ z : E, z ∉ span ℝ ({h,x} : Set E) ∧
      ∀ w : E, ∃ t : ℝ, w - t • z ∈ span ℝ ({h,x} : Set E) := by
  have pair : Set.range ![h,x] = ({h,x} : Set E) := by
    ext y
    simp [or_comm]
  have dim := finrank_span_eq_card (normals_independent r m)
  rw [pair,Fintype.card_fin] at dim
  have ex : ∃ z : E, z ∉ span ℝ ({h,x} : Set E) := by
    by_contra! H
    rw [Submodule.eq_top_iff'.mpr H,finrank_top,finrank_euclideanSpace_fin] at dim
    omega
  obtain ⟨z,hz⟩ := ex
  have inc : span ℝ ({h,x} : Set E) < span ℝ (insert z ({h,x} : Set E)) :=
    lt_of_le_not_ge (Submodule.span_mono (Set.subset_insert _ _))
      (fun he => hz (he (Submodule.subset_span (Set.mem_insert _ _))))
  have full : span ℝ (insert z ({h,x} : Set E)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have lo := Submodule.finrank_lt_finrank_of_lt inc
    have hi := (span ℝ (insert z ({h,x} : Set E))).finrank_le
    rw [finrank_euclideanSpace_fin] at hi ⊢
    omega
  refine ⟨z,hz,fun w => ?_⟩
  obtain ⟨t,y,hy,eq⟩ := mem_span_insert.mp (Submodule.eq_top_iff'.mp full w)
  exact ⟨t,by rw [eq,add_sub_cancel_left];exact hy⟩

#print axioms Touch.unique_mod
#print axioms transverse_axis
end WinterCross
end
end

/- Source file Formal/Lean/WinterSectionSupport.lean -/
section

open Set Submodule
open scoped RealInnerProductSpace
noncomputable section
namespace WinterCross
set_option maxHeartbeats 850000
variable {n : ℕ} {a : Fin n → E} {i j k : Fin n} {h x z : E}

/-- Slope measured in the section coordinate. Only nonzero denominators are used. -/
def ratio (a : Fin n → E) (x z : E) (j : Fin n) : ℝ := ⟪z,a j⟫ / ⟪x,a j⟫

/-- At this height the indicated pair of opposite signs has coincident slopes. -/
def crossing (a : Fin n → E) (h x z : E) (jk : Fin n × Fin n) : ℝ :=
  (ratio a x z jk.1 - ratio a x z jk.2) / (ratio a x h jk.2 - ratio a x h jk.1)

theorem ratio_pos (r : Rays a i h) (hj : ⟪x,a j⟫ < 0) (hk : 0 < ⟪x,a k⟫) :
    0 < ratio a x h k - ratio a x h j := by
  have pj := r.pos j (by rintro rfl; simp [r.center] at hj)
  have pk := r.pos k (by rintro rfl; simp [r.center] at hk)
  exact sub_pos.mpr ((div_neg_of_pos_of_neg pj hj).trans (div_pos pk hk))

theorem ratio_add (a : Fin n → E) (x z h : E) (c : ℝ) (j : Fin n) :
    ratio a x (z + c • h) j = ratio a x z j + c * ratio a x h j := by
  rw [ratio,inner_add_left,real_inner_smul_left,add_div,mul_div_assoc]
  rfl

theorem crossing_le (r : Rays a i h) (hj : ⟪x,a j⟫ < 0) (hk : 0 < ⟪x,a k⟫)
    {c : ℝ} (hc : c ≤ crossing a h x z (j,k)) :
    ratio a x (z + c • h) k ≤ ratio a x (z + c • h) j := by
  have cmp : c * (ratio a x h k - ratio a x h j) ≤ ratio a x z j - ratio a x z k :=
    (le_div_iff₀ (ratio_pos r hj hk)).mp hc
  rw [ratio_add,ratio_add]
  linarith

theorem crossing_eq (r : Rays a i h) (hj : ⟪x,a j⟫ < 0) (hk : 0 < ⟪x,a k⟫)
    {c : ℝ} (hc : c = crossing a h x z (j,k)) :
    ratio a x (z + c • h) k = ratio a x (z + c • h) j := by
  have cmp : c * (ratio a x h k - ratio a x h j) = ratio a x z j - ratio a x z k :=
    (eq_div_iff (ratio_pos r hj hk).ne').mp hc
  rw [ratio_add,ratio_add]
  linarith

/-- Minimize over all opposite-sign pairs, retaining ties. The resulting bound is
valid for every generator, including the center. -/
theorem touch_exists (r : Rays a i h) (g : generic a i x) (m : mixed a x Finset.univ)
    (z : E) : ∃ u : E, Touch a x u ∧ u - z ∈ span ℝ ({h,x} : Set E) := by
  let pairs := Finset.univ.filter (fun jk : Fin n × Fin n =>
    ⟪x,a jk.1⟫ < 0 ∧ 0 < ⟪x,a jk.2⟫)
  have mem (j k : Fin n) (hj : ⟪x,a j⟫ < 0) (hk : 0 < ⟪x,a k⟫) :
      (j,k) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,hk⟩
  have hp : pairs.Nonempty := by
    obtain ⟨⟨j,_,hj⟩,⟨k,_,hk⟩⟩ := m
    exact ⟨(j,k),mem j k hj hk⟩
  obtain ⟨⟨j,k⟩,jk,best⟩ := Finset.exists_min_image pairs (crossing a h x z) hp
  have hj : ⟪x,a j⟫ < 0 := (Finset.mem_filter.mp jk).2.1
  have hk : 0 < ⟪x,a k⟫ := (Finset.mem_filter.mp jk).2.2
  let c := crossing a h x z (j,k)
  let w := z + c • h
  let d := ratio a x w j
  have same : ratio a x w k = d := crossing_eq r hj hk rfl
  have ub (l : Fin n) : ⟪w,a l⟫ ≤ d * ⟪x,a l⟫ := by
    by_cases li : l = i
    · simp [li,r.center]
    rcases (g l li).lt_or_gt with hl | hl
    · apply (le_div_iff_of_neg hl).mp
      exact same.ge.trans (crossing_le r hl hk (best _ (mem l k hl hk)))
    · exact (div_le_iff₀ hl).mp (crossing_le r hj hl (best _ (mem j l hj hl)))
  refine ⟨w - d • x,⟨?_,⟨j,hj,?_⟩,⟨k,hk,?_⟩⟩,?_⟩
  · intro l
    rw [inner_sub_left,real_inner_smul_left]
    exact sub_nonpos.mpr (ub l)
  · rw [inner_sub_left,real_inner_smul_left,sub_eq_zero]
    exact (div_eq_iff hj.ne).mp (show ⟪w,a j⟫ / ⟪x,a j⟫ = d from rfl)
  · rw [inner_sub_left,real_inner_smul_left,sub_eq_zero]
    exact (div_eq_iff hk.ne').mp same
  · refine mem_span_pair.mpr ⟨c,-d,?_⟩
    dsimp only [w]
    rw [neg_smul]
    abel

#print axioms touch_exists
end WinterCross
end
end

/- Source file Formal/Lean/WinterSections.lean -/
section

open Set Submodule
open scoped RealInnerProductSpace
noncomputable section
namespace WinterCross
set_option maxHeartbeats 850000
variable {n : ℕ} {a : Fin n → E} {i : Fin n} {h x u v z w : E} {F : Finset (Fin n)}

def hit (a : Fin n → E) (u : E) := Finset.univ.filter (fun j => ⟪u,a j⟫ = 0)

theorem mem_hit (a : Fin n → E) (u : E) (j : Fin n) : j ∈ hit a u ↔ ⟪u,a j⟫ = 0 := by
  simp [hit]

theorem hit_scale (a : Fin n → E) (u : E) {t : ℝ} (ht : t ≠ 0) :
    hit a (t • u) = hit a u := by
  ext j
  simp only [mem_hit,real_inner_smul_left,mul_eq_zero,ht,false_or]

theorem hit_iff : (supp a F ∧ mixed a x F) ↔
    ∃ u : E, u ≠ 0 ∧ Touch a x u ∧ F = hit a u := by
  constructor
  · rintro ⟨⟨u,nz,ex⟩,⟨j,hj,sj⟩,⟨k,hk,sk⟩⟩
    refine ⟨u,nz,⟨fun l => (ex l).1,⟨j,sj,(ex j).2.mp hj⟩,⟨k,sk,(ex k).2.mp hk⟩⟩,?_⟩
    exact Finset.ext fun l => (ex l).2.trans (mem_hit _ _ l).symm
  · rintro ⟨u,nz,hu,rfl⟩
    obtain ⟨j,hj,ej⟩ := hu.negative
    obtain ⟨k,hk,ek⟩ := hu.positive
    exact ⟨⟨u,nz,fun l => ⟨hu.bound l,mem_hit a u l⟩⟩,
      ⟨j,(mem_hit _ _ _).mpr ej,hj⟩,⟨k,(mem_hit _ _ _).mpr ek,hk⟩⟩

theorem Touch.zero_of_mem (r : Rays a i h) (hu : Touch a x u)
    (mem : u ∈ span ℝ ({h,x} : Set E)) : u = 0 := by
  obtain ⟨j,hj,_⟩ := hu.negative
  obtain ⟨k,hk,_⟩ := hu.positive
  have m : mixed a x Finset.univ :=
    ⟨⟨j,Finset.mem_univ _,hj⟩,⟨k,Finset.mem_univ _,hk⟩⟩
  exact hu.unique_mod r (touch_zero m) (by rwa [sub_zero])

/-- Opposite nonzero classes must give different exposed faces. If the faces agreed,
the sum would still touch both sides and would vanish modulo the two fixed directions.
The full-span assumption is used only at the last step. -/
theorem Touch.opposite (r : Rays a i h) (hu : Touch a x u) (hv : Touch a x v)
    (nz : u ≠ 0) (mem : u+v ∈ span ℝ ({h,x} : Set E)) :
    hit a u ≠ hit a v := by
  intro e
  have add (l : Fin n) (eq : ⟪u,a l⟫ = 0) : ⟪u+v,a l⟫ = 0 := by
    have same := (mem_hit a u l).mpr eq
    rw [e] at same
    rw [inner_add_left,eq,(mem_hit a v l).mp same,add_zero]
  have sum : Touch a x (u+v) := by
    obtain ⟨j,hj,ej⟩ := hu.negative
    obtain ⟨k,hk,ek⟩ := hu.positive
    exact ⟨fun l => by rw [inner_add_left]; exact add_nonpos (hu.bound l) (hv.bound l),
      ⟨j,hj,add j ej⟩,⟨k,hk,add k ek⟩⟩
  have eq := sum.zero_of_mem r mem
  apply nz
  apply r.full
  intro l
  have d : ⟪u+v,a l⟫ = 0 := by rw [eq,inner_zero_left]
  rw [inner_add_left] at d
  linarith [hu.bound l,hv.bound l]

theorem Touch.same_positive (r : Rays a i h) (hw : Touch a x w) (hu : Touch a x u)
    {t : ℝ} (ht : 0 < t) (h₁ : w - t • z ∈ span ℝ ({h,x} : Set E))
    (h₂ : u - z ∈ span ℝ ({h,x} : Set E)) : hit a w = hit a u := by
  have H := (span ℝ ({h,x} : Set E)).sub_mem h₁
    ((span ℝ ({h,x} : Set E)).smul_mem t h₂)
  rw [smul_sub,sub_sub_sub_cancel_right] at H
  rw [hw.unique_mod r (hu.scale ht.le) H,hit_scale a u ht.ne']

/-- In dimension three the quotient by h and x is a line. Each of its two
orientations gives exactly one supporting face meeting both sides. -/
theorem two_sections (r : Rays a i h) (g : generic a i x) (m : mixed a x Finset.univ) :
    ∃ F G, F ≠ G ∧ ∀ H, (supp a H ∧ mixed a x H) ↔ H = F ∨ H = G := by
  obtain ⟨z,hz,rep⟩ := transverse_axis r m
  obtain ⟨u,hu,zu⟩ := touch_exists r g m z
  obtain ⟨v,hv,zv⟩ := touch_exists r g m (-z)
  have un : u ≠ 0 := by
    rintro rfl
    rw [zero_sub,Submodule.neg_mem_iff] at zu
    exact hz zu
  have vn : v ≠ 0 := by
    rintro rfl
    rw [zero_sub,neg_neg] at zv
    exact hz zv
  have plus : u + v ∈ span ℝ ({h,x} : Set E) := by
    have eq := (span ℝ ({h,x} : Set E)).add_mem zu zv
    rw [←add_sub_add_comm, add_neg_cancel,sub_zero] at eq
    exact eq
  refine ⟨hit a u,hit a v,hu.opposite r hv un plus,fun H => ?_⟩
  rw [hit_iff]
  constructor
  · rintro ⟨w,nw,hw,rfl⟩
    obtain ⟨t,ht⟩ := rep w
    rcases lt_trichotomy t 0 with tn | rfl | tp
    · right
      exact hw.same_positive r hv (neg_pos.mpr tn)
        (by rw [neg_smul,smul_neg,neg_neg]; exact ht) zv
    · rw [zero_smul,sub_zero] at ht
      exact (nw (hw.zero_of_mem r ht)).elim
    · exact Or.inl (hw.same_positive r hu tp ht zu)
  · rintro (rfl | rfl)
    · exact ⟨u,un,hu,rfl⟩
    · exact ⟨v,vn,hv,rfl⟩

#print axioms Touch.opposite
#print axioms two_sections
end WinterCross
end
end

/- Source file Formal/Lean/WinterRaySlice.lean -/
section
open Set Submodule
open scoped RealInnerProductSpace
noncomputable section
namespace WinterCross
set_option maxHeartbeats 850000
variable {n : ℕ} {a : Fin n → E} {i j k : Fin n} {u h x : E} {F : Finset (Fin n)}

/-- A ray meeting the plane with prescribed height one. -/
def slice (h z : E) : E := ⟪h,z⟫⁻¹ • z

theorem slice_inner (h z w : E) : ⟪w,slice h z⟫ = ⟪w,z⟫ / ⟪h,z⟫ := by
  rw [slice, real_inner_smul_right, div_eq_mul_inv, mul_comm]

theorem Rays.height (r : Rays a i h) (ji : j ≠ i) : ⟪h,slice h (a j)⟫ = 1 := by
  rw [slice_inner, div_self (r.pos j ji).ne']

theorem Rays.slice_inj (r : Rays a i h) (ji : j ≠ i) (ki : k ≠ i)
    (e : slice h (a j) = slice h (a k)) : j = k := by
  by_contra ne
  apply r.separate j k ji.symm ki (Ne.symm ne)
  refine mem_span_singleton.mpr ⟨⟪h,a k⟫ * ⟪h,a j⟫⁻¹,?_⟩
  rw [mul_smul, ← slice, e, slice, smul_inv_smul₀ (r.pos k ki).ne']

theorem Rays.slice_neg (r : Rays a i h) : ⟪x,slice h (a j)⟫ < 0 ↔ ⟪x,a j⟫ < 0 := by
  by_cases ji : j = i
  · simp [ji, r.center, slice_inner]
  rw [slice_inner, div_lt_iff₀ (r.pos j ji), zero_mul]

theorem Rays.slice_pos (r : Rays a i h) : 0 < ⟪x,slice h (a j)⟫ ↔ 0 < ⟪x,a j⟫ := by
  by_cases ji : j = i
  · simp [ji, r.center, slice_inner]
  rw [slice_inner, lt_div_iff₀ (r.pos j ji), zero_mul]

theorem Rays.slice_mixed (r : Rays a i h) (m : mixed a x F) :
    ∃ p q, p ∈ F.erase i ∧ q ∈ F.erase i ∧
      ⟪x,slice h (a p)⟫ < 0 ∧ 0 < ⟪x,slice h (a q)⟫ := by
  obtain ⟨⟨p,hp,tp⟩,⟨q,hq,tq⟩⟩ := m
  have pi : p ≠ i := by rintro rfl; simp [r.center] at tp
  have qi : q ≠ i := by rintro rfl; simp [r.center] at tq
  exact ⟨p,q,Finset.mem_erase.mpr ⟨pi,hp⟩,Finset.mem_erase.mpr ⟨qi,hq⟩,
    r.slice_neg.mpr tp,r.slice_pos.mpr tq⟩

/-- On a supporting plane in three dimensions, height and one separating
coordinate determine a vector. Surjectivity follows by linear interpolation. -/
theorem plane_unique {p q : E} (hu : u ≠ 0) (pu : ⟪u,p⟫ = 0) (qu : ⟪u,q⟫ = 0)
    (ph : ⟪h,p⟫ = 1) (qh : ⟪h,q⟫ = 1) (pq : ⟪x,p⟫ < ⟪x,q⟫)
    {b c : E} (bu : ⟪u,b⟫ = 0) (cu : ⟪u,c⟫ = 0)
    (bh : ⟪h,b⟫ = ⟪h,c⟫) (bx : ⟪x,b⟫ = ⟪x,c⟫) : b = c := by
  let U := (ℝ ∙ u)ᗮ
  let T := (((innerₗ E h).prod (innerₗ E x)).comp U.subtype)
  have dim : Module.finrank ℝ U = Module.finrank ℝ (ℝ × ℝ) := by
    have d := (ℝ ∙ u).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hu, finrank_euclideanSpace, Fintype.card_fin] at d
    rw [Module.finrank_prod, Module.finrank_self]
    unfold U
    omega
  have sur : Function.Surjective T := by
    rintro ⟨s,t⟩
    let l := (t - s * ⟪x,p⟫) / (⟪x,q⟫ - ⟪x,p⟫)
    refine ⟨⟨s • p + l • (q - p), mem_orthogonal_singleton_iff_inner_right.mpr ?_⟩, ?_⟩
    · simp [inner_add_right, real_inner_smul_right, inner_sub_right, pu, qu]
    · apply Prod.ext
      · change ⟪h,s • p + l • (q-p)⟫ = s
        simp [inner_add_right, real_inner_smul_right, inner_sub_right, ph, qh]
      · change ⟪x,s • p + l • (q-p)⟫ = t
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_sub_right]
        unfold l
        rw [div_mul_cancel₀ _ (sub_pos.mpr pq).ne']
        ring
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim (f := T)).mpr sur
  have eb : b ∈ U := mem_orthogonal_singleton_iff_inner_right.mpr bu
  have ec : c ∈ U := mem_orthogonal_singleton_iff_inner_right.mpr cu
  exact congrArg Subtype.val (inj (show T ⟨b,eb⟩ = T ⟨c,ec⟩ from Prod.ext bh bx))

/-- A point of the slice is the affine interpolant of two points with
different separating coordinate. This identity uses no division. -/
theorem plane_interpolate {p q b : E} (hu : u ≠ 0)
    (pu : ⟪u,p⟫ = 0) (qu : ⟪u,q⟫ = 0) (bu : ⟪u,b⟫ = 0)
    (ph : ⟪h,p⟫ = 1) (qh : ⟪h,q⟫ = 1) (bh : ⟪h,b⟫ = 1)
    (pq : ⟪x,p⟫ < ⟪x,q⟫) :
    (⟪x,q⟫ - ⟪x,b⟫) • p + (⟪x,b⟫ - ⟪x,p⟫) • q = (⟪x,q⟫ - ⟪x,p⟫) • b := by
  apply plane_unique hu pu qu ph qh pq
  · simp [inner_add_right, real_inner_smul_right, pu, qu]
  · simp [real_inner_smul_right, bu]
  · simp only [inner_add_right, real_inner_smul_right, ph, qh, bh]
    ring
  · simp only [inner_add_right, real_inner_smul_right]
    ring

/-- Two signs on one supporting plane give a coordinate separating
all the rays of the face except the central zero ray. -/
theorem Rays.coord_inj (r : Rays a i h) (sf : supp a F) (m : mixed a x F) :
    Set.InjOn (fun l => ⟪x,slice h (a l)⟫) ↑(F.erase i) := by
  obtain ⟨u,hu,ex⟩ := sf
  obtain ⟨p,q,hp,hq,lo,hi⟩ := r.slice_mixed m
  have up (l) (hl : l ∈ F.erase i) : ⟪u,slice h (a l)⟫ = 0 := by
    rw [slice_inner, (ex l).2.mp (Finset.mem_erase.mp hl).2, zero_div]
  have ht (l) (hl : l ∈ F.erase i) := r.height (Finset.mem_erase.mp hl).1
  intro l hl k hk he
  apply r.slice_inj (Finset.mem_erase.mp hl).1 (Finset.mem_erase.mp hk).1
  exact plane_unique hu (up p hp) (up q hq) (ht p hp) (ht q hq) (lo.trans hi)
    (up l hl) (up k hk) ((ht l hl).trans (ht k hk).symm) he

#print axioms plane_unique
#print axioms plane_interpolate
#print axioms Rays.coord_inj
end WinterCross
end
end

/- Source file Formal/Lean/WinterFacetNeighbors.lean -/
section
open Set Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace WinterCross
set_option maxHeartbeats 850000
variable {n : ℕ} {a : Fin n → E} {i j k : Fin n} {u h x : E}
  {F G : Finset (Fin n)}

/-- An exposing functional on a supporting face can be extended to
the original finite family by a sufficiently small perturbation. -/
theorem supp.restrict (sf : supp a F) (v : E) (neg : ∀ l ∈ F, ⟪v,a l⟫ ≤ 0)
    (zeros : ∀ l, l ∈ G ↔ l ∈ F ∧ ⟪v,a l⟫ = 0) : supp a G := by
  obtain ⟨u,hu,ex⟩ := sf
  have ct : Continuous (fun t : ℝ => u + t • v) := by fun_prop
  have nz : ∀ᶠ t : ℝ in 𝓝 0, u + t • v ≠ 0 :=
    (ct.tendsto 0).eventually (eventually_ne_nhds (by simpa using hu))
  have neg' : ∀ᶠ t : ℝ in 𝓝 0, ∀ l, l ∉ F → ⟪u + t • v, a l⟫ < 0 := by
    refine eventually_all.mpr fun l => ?_
    by_cases hl : l ∈ F
    · exact Eventually.of_forall fun _ h => (h hl).elim
    have e : ⟪u,a l⟫ < 0 := lt_of_le_of_ne (ex l).1 (fun h => hl ((ex l).2.mpr h))
    have cl : Continuous (fun t : ℝ => ⟪u + t • v,a l⟫) := by fun_prop
    exact ((cl.tendsto 0).eventually_lt_const (u := 0) (by simpa using e)).mono
      (fun _ ht _ => ht)
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,nt,off⟩ := (pos.and ((nz.and neg').filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨u + t • v,nt,fun l => ?_⟩
  rw [zeros]
  by_cases hl : l ∈ F
  · rw [inner_add_left, (ex l).2.mp hl, zero_add, real_inner_smul_left]
    exact ⟨mul_nonpos_of_nonneg_of_nonpos ht.le (neg l hl),by simp [hl, ht.ne']⟩
  · have e := off l hl
    exact ⟨e.le, iff_of_false (fun p => hl p.1) e.ne⟩

/-- A highest ray for the chosen coordinate exposes a two-label face.
Mixed signs ensure the extremizer is unique. -/
theorem Rays.top_neighbor (r : Rays a i h) (sf : supp a F) (m : mixed a x F) :
    ∃ j ∈ F.erase i, 0 < ⟪x,a j⟫ ∧ near a i j ∧
      ∀ l ∈ F.erase i, ⟪x,slice h (a l)⟫ ≤ ⟪x,slice h (a j)⟫ := by
  obtain ⟨_,q,_,hq,_,hi⟩ := r.slice_mixed m
  let y := fun l => ⟪x,slice h (a l)⟫
  obtain ⟨j,hj,mj⟩ := Finset.exists_max_image (F.erase i) y ⟨q,hq⟩
  have ji := (Finset.mem_erase.mp hj).1
  have fi : i ∈ F := by
    obtain ⟨u,_,ex⟩ := sf
    exact (ex i).2.mpr (by simp [r.center])
  refine ⟨j,hj,r.slice_pos.mp (hi.trans_le (mj q hq)),⟨ji.symm,?_⟩,mj⟩
  let v := x - y j • h
  have f (l) (li : l ≠ i) : ⟪v,a l⟫ = (y l - y j) * ⟪h,a l⟫ := by
    unfold v
    rw [inner_sub_left, real_inner_smul_left, sub_mul, show y l = ⟪x,a l⟫ / ⟪h,a l⟫
      from slice_inner _ _ _, div_mul_cancel₀ _ (r.pos l li).ne']
  refine sf.restrict v ?_ ?_
  · intro l hl
    by_cases li : l = i
    · simp [li,r.center]
    rw [f l li]
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (mj l (Finset.mem_erase.mpr ⟨li,hl⟩))) (r.pos l li).le
  · intro l
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨fi,by simp [r.center]⟩
      · exact ⟨(Finset.mem_erase.mp hj).2,by rw [f _ ji, sub_self, zero_mul]⟩
    · rintro ⟨hl,el⟩
      by_cases li : l = i
      · exact Or.inl li
      rw [f l li] at el
      have eq := sub_eq_zero.mp ((mul_eq_zero.mp el).resolve_right (r.pos l li).ne')
      exact Or.inr (r.coord_inj sf m (Finset.mem_erase.mpr ⟨li,hl⟩) hj eq)

/-- No interior point of the normalized segment can be exposed as an edge. -/
theorem Rays.not_between {l : Fin n} (r : Rays a i h) (sf : supp a F)
    (hj : j ∈ F.erase i) (hk : k ∈ F.erase i) (hl : l ∈ F.erase i)
    (low : ⟪x,slice h (a j)⟫ < ⟪x,slice h (a l)⟫)
    (high : ⟪x,slice h (a l)⟫ < ⟪x,slice h (a k)⟫) : ¬ near a i l := by
  rintro ⟨_,v,_,ev⟩
  obtain ⟨u,hu,ex⟩ := sf
  have up (s) (hs : s ∈ F.erase i) : ⟪u,slice h (a s)⟫ = 0 := by
    rw [slice_inner, (ex s).2.mp (Finset.mem_erase.mp hs).2, zero_div]
  have ht (s) (hs : s ∈ F.erase i) := r.height (Finset.mem_erase.mp hs).1
  have v0 : ⟪v,slice h (a l)⟫ = 0 := by
    rw [slice_inner, (ev l).2.mp (by simp), zero_div]
  have vn (s) (hs : s ∈ F.erase i) (sl : s ≠ l) : ⟪v,slice h (a s)⟫ < 0 := by
    have si := (Finset.mem_erase.mp hs).1
    apply r.slice_neg.mpr
    exact lt_of_le_of_ne (ev s).1 (fun e => by
      have := (ev s).2.mpr e
      simp [si,sl] at this)
  have vj := vn j hj (by rintro rfl; exact lt_irrefl _ low)
  have vk := vn k hk (by rintro rfl; exact lt_irrefl _ high)
  have eq := congrArg (fun z => ⟪v,z⟫)
    (plane_interpolate hu (up j hj) (up k hk) (up l hl) (ht j hj) (ht k hk) (ht l hl)
      (low.trans high))
  simp only [inner_add_right,real_inner_smul_right,v0,mul_zero] at eq
  exact (add_neg (mul_neg_of_pos_of_neg (sub_pos.mpr high) vj)
    (mul_neg_of_pos_of_neg (sub_pos.mpr low) vk)).ne eq

/-- A supporting face on which the coordinate changes sign has exactly two
neighbors of the central vertex. No genericity assumption is needed. -/
theorem two_neighbors_of_mixed (r : Rays a i h) (sf : supp a F) (m : mixed a x F) :
    ∃ j k, ⟪x,a j⟫ < 0 ∧ 0 < ⟪x,a k⟫ ∧
      ∀ l, (l ∈ F ∧ near a i l) ↔ l = j ∨ l = k := by
  have mn : mixed a (-x) F := by
    obtain ⟨⟨p,hp,tp⟩,⟨q,hq,tq⟩⟩ := m
    exact ⟨⟨q,hq,by simpa [inner_neg_left] using tq⟩,
      ⟨p,hp,by simpa [inner_neg_left] using tp⟩⟩
  obtain ⟨j,hj,tj,nj,mj⟩ := r.top_neighbor sf mn
  obtain ⟨k,hk,tk,nk,mk⟩ := r.top_neighbor sf m
  simp only [inner_neg_left, neg_le_neg_iff, Left.neg_pos_iff] at tj mj
  refine ⟨j,k,tj,tk,fun l => ?_⟩
  constructor
  · rintro ⟨fl,nl⟩
    have hl := Finset.mem_erase.mpr ⟨nl.1.symm,fl⟩
    by_contra! hne
    have low := lt_of_le_of_ne (mj l hl) (fun e => hne.1 (r.coord_inj sf m hj hl e).symm)
    have high := lt_of_le_of_ne (mk l hl) (fun e => hne.2 (r.coord_inj sf m hl hk e))
    exact r.not_between sf hj hk hl low high nl
  · rintro (rfl | rfl)
    · exact ⟨(Finset.mem_erase.mp hj).2,nj⟩
    · exact ⟨(Finset.mem_erase.mp hk).2,nk⟩

theorem two_neighbors (r : Rays a i h) (_g : generic a i x) (sf : supp a F) (m : mixed a x F) :
    ∃ j k, ⟪x,a j⟫ < 0 ∧ 0 < ⟪x,a k⟫ ∧
      ∀ l, (l ∈ F ∧ near a i l) ↔ l = j ∨ l = k :=
  two_neighbors_of_mixed r sf m

#print axioms supp.restrict
#print axioms Rays.top_neighbor
#print axioms Rays.not_between
#print axioms two_neighbors_of_mixed
#print axioms two_neighbors
end WinterCross
end
end

/- Source file Formal/Lean/WinterCrossings.lean -/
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
lemma cut_once (r : Rays (ray P i) i h) (g : generic (ray P i) i x) (F : Finset (Fin n)) :
    crossings P i F x = if supp (ray P i) F ∧ mixed (ray P i) x F then 1 else 0 := by
  by_cases m : mixed (ray P i) x F
  · by_cases s : supp (ray P i) F
    · rw [ite_eq_left ⟨s,m⟩]
      obtain ⟨j,k,hj,hk,one⟩ := two_neighbors r g s m
      have fc := (facet_iff r m).mpr s
      rcases lt_trichotomy j k with jk|jk|jk
      · exact one_corner fc jk (mul_neg_of_neg_of_pos hj hk) one
      · subst j; linarith
      · exact one_corner fc jk (mul_neg_of_pos_of_neg hk hj)
          (fun l => (one l).trans or_comm)
    · have f := mt (facet_iff r m).mp s
      simp only [crossings,perFace,ite_eq_right f, s, false_and, ite_false]
  · simp [no_cut m,m]

def total (P : Fin n → E) (i : Fin n) (x : E) := ∑ F, crossings P i F x

lemma total_two (r : Rays (ray P i) i h) (g : generic (ray P i) i x)
    (m : mixed (ray P i) x Finset.univ) : total P i x = 2 := by
  obtain ⟨F,G,ne,c⟩ := two_sections r g m
  have split (H) : crossings P i H x =
      (if H = F then 1 else 0) + (if H = G then 1 else 0) := by
    simp only [cut_once r g,c]
    by_cases hf : H = F
    · simp [hf,ne]
    · simp [hf]
  simp [total,split, Finset.sum_add_distrib,one_add_one_eq_two]

lemma total_zero (m : ¬mixed (ray P i) x Finset.univ) : total P i x = 0 := by
  apply Finset.sum_eq_zero
  intro F _
  apply no_cut
  rintro ⟨⟨j,_,hj⟩,k,_,hk⟩
  exact m ⟨⟨j,Finset.mem_univ _,hj⟩,k,Finset.mem_univ _,hk⟩

def won (P : Fin n → E) (i : Fin n) :=
  (normalCone (poly P) (P i)).indicator (fun _ => (1:ℝ))

theorem pointwise (r : Rays (ray P i) i h) (g : generic (ray P i) i x) (nz : x ≠ 0) :
    total P i x = 2 * (1 - won P i x - won P i (-x)) := by
  have plus : x ∈ normalCone (poly P) (P i) ↔ ∀ j, ⟪x,ray P i j⟫ ≤ 0 := by
    rw [WinterEndpoint.normal_iff];simp only [ray,inner_sub_right,sub_nonpos,real_inner_comm x]
  have minus : -x ∈ normalCone (poly P) (P i) ↔ ∀ j, 0 ≤ ⟪x,ray P i j⟫ := by
    rw [WinterEndpoint.normal_iff];simp only [ray,inner_sub_right,sub_nonneg,inner_neg_right,neg_le_neg_iff,
      real_inner_comm x]
  by_cases lo : ∃ j, ⟪x,ray P i j⟫ < 0
  · obtain ⟨j,hj⟩ := lo
    have ne := mt minus.mp (fun f => (not_le.mpr hj) (f j))
    by_cases hi : ∃ k, 0 < ⟪x,ray P i k⟫
    · obtain ⟨k,hk⟩ := hi
      have nn := mt plus.mp (fun f => (not_le.mpr hk) (f k))
      rw [total_two r g ⟨⟨j,Finset.mem_univ _,hj⟩,k,Finset.mem_univ _,hk⟩]
      simp [won,nn,ne]
    · push Not at hi
      rw [total_zero (by rintro ⟨_,k,_,hk⟩;exact not_lt.mpr (hi k) hk)]
      simp [won,plus.mpr hi,ne]
  · push Not at lo
    have nn := mt plus.mp (fun f => nz (r.full x (fun j => le_antisymm (f j) (lo j))))
    rw [total_zero (by rintro ⟨⟨k,_,hk⟩,_⟩;exact not_lt.mpr (lo k) hk)]
    simp [won,nn,minus.mpr lo]
#print axioms cut_once
#print axioms total_two
#print axioms pointwise
end WinterCross
end
end

/- Source file Formal/Lean/WinterGaussGram.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace WinterGauss
set_option maxHeartbeats 850000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The two linear observations of a standard Gaussian vector. -/
def pair (u v x : E) : Plane := WithLp.toLp 2 ![⟪u,x⟫,⟪v,x⟫]

omit [FiniteDimensional ℝ E] in
theorem pair_meas (u v : E) : Measurable (pair u v) := by
  apply (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp
  apply Measurable.of_eval
  intro i
  fin_cases i <;> simp <;> fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem pair_inner (u v x : E) (w : Plane) :
    ⟪pair u v x,w⟫ = ⟪x,w 0 • u + w 1 • v⟫ := by
  simp only [pair,PiLp.inner_apply,Fin.sum_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one,Real.inner_apply,inner_add_right,
    real_inner_smul_right,real_inner_comm x u,real_inner_comm x v]
  ring

theorem pair_char (u v : E) (w : Plane) :
    charFun ((stdGaussian E).map (pair u v)) w =
      charFun (stdGaussian E) (w 0 • u + w 1 • v) := by
  rw [charFun_apply,charFun_apply,
      integral_map (pair_meas u v).aemeasurable (by fun_prop)]
  simp_rw [pair_inner]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {u v : E} {r s : F}

theorem gram_law (hu : ‖u‖ = ‖r‖) (hv : ‖v‖ = ‖s‖) (h : ⟪u,v⟫ = ⟪r,s⟫) :
    (stdGaussian E).map (pair u v) = (stdGaussian F).map (pair r s) := by
  apply Measure.ext_of_charFun
  funext w
  have K : ‖w 0 • u + w 1 • v‖ = ‖w 0 • r + w 1 • s‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [norm_add_sq_real,norm_smul,real_inner_smul_left,real_inner_smul_right,
      hu,hv,h]
  rw [pair_char,pair_char,charFun_stdGaussian,charFun_stdGaussian,K]

def prob (u v : E) := (stdGaussian E).real {x | ⟪u,x⟫ * ⟪v,x⟫ < 0}

theorem gram_prob (hu : ‖u‖ = ‖r‖) (hv : ‖v‖ = ‖s‖) (h : ⟪u,v⟫ = ⟪r,s⟫) :
    prob u v = prob r s := by
  let A := {w : Plane | w 0 * w 1 < 0}
  have hm : MeasurableSet A := measurableSet_lt (by fun_prop) measurable_const
  have H := congrArg (fun μ : Measure Plane => μ A) (gram_law hu hv h)
  rw [Measure.map_apply (pair_meas u v) hm,Measure.map_apply (pair_meas r s) hm] at H
  exact congrArg ENNReal.toReal H

#print axioms gram_law
#print axioms gram_prob

end WinterGauss
end
end

/- Source file Formal/Lean/WinterGaussSigns.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace WinterGauss
set_option maxHeartbeats 850000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The middle sign belongs to one of the endpoints. This remains true
when the coefficient of the middle term vanishes. -/
theorem split_sign {a b c α β γ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (pa : 0 < α) (pb : 0 < β) (pg : 0 ≤ γ) (L : γ*b = α*a + β*c) :
    (if a*c < 0 then (1:ℝ) else 0) =
      (if a*b < 0 then (1:ℝ) else 0) + (if b*c < 0 then (1:ℝ) else 0) := by
  rcases ha.lt_or_gt with A|A <;> rcases hb.lt_or_gt with B|B <;>
    rcases hc.lt_or_gt with C|C
  · simp [not_lt.mpr (mul_pos_of_neg_of_neg A B).le,not_lt.mpr (mul_pos_of_neg_of_neg A C).le,
      not_lt.mpr (mul_pos_of_neg_of_neg B C).le]
  · simp [not_lt.mpr (mul_pos_of_neg_of_neg A B).le,mul_neg_of_neg_of_pos A C,
      mul_neg_of_neg_of_pos B C]
  · exact False.elim ((not_lt.mpr (mul_nonneg pg B.le)) (L.trans_lt
      (add_neg (mul_neg_of_pos_of_neg pa A) (mul_neg_of_pos_of_neg pb C))))
  · simp [mul_neg_of_neg_of_pos A B,mul_neg_of_neg_of_pos A C,not_lt.mpr (mul_pos B C).le]
  · simp [mul_neg_of_pos_of_neg A B,mul_neg_of_pos_of_neg A C,
      not_lt.mpr (mul_pos_of_neg_of_neg B C).le]
  · exact False.elim ((not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos pg B.le))
      ((add_pos (mul_pos pa A) (mul_pos pb C)).trans_eq L.symm))
  · simp [not_lt.mpr (mul_pos A B).le,mul_neg_of_pos_of_neg A C,mul_neg_of_pos_of_neg B C]
  · simp [not_lt.mpr (mul_pos A B).le,not_lt.mpr (mul_pos A C).le,not_lt.mpr (mul_pos B C).le]

theorem avoid {u : E} (hu : u ≠ 0) : ∀ᵐ x ∂stdGaussian E, ⟪u,x⟫ ≠ 0 := by
  have n : innerSL ℝ u ≠ 0 := by
    intro h
    have e : ⟪u,u⟫ = 0 := by rw [← innerSL_apply_apply,h]; rfl
    exact hu (inner_self_eq_zero.mp e)
  exact Winter.Fibres.avoid n 0

def test (u v x : E) : ℝ := if ⟪u,x⟫ * ⟪v,x⟫ < 0 then 1 else 0

theorem test_int (u v : E) : Integrable (test u v) (stdGaussian E) := by
  have m : MeasurableSet {x : E | ⟪u,x⟫ * ⟪v,x⟫ < 0} :=
    measurableSet_lt (by fun_prop) measurable_const
  exact (integrable_const (1:ℝ)).indicator m

theorem prob_int (u v : E) : prob u v = ∫ x, test u v x ∂stdGaussian E := by
  have m : MeasurableSet {x : E | ⟪u,x⟫ * ⟪v,x⟫ < 0} :=
    measurableSet_lt (by fun_prop) measurable_const
  exact (integral_indicator_one m).symm

theorem prob_add {u v w : E} {α β γ : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (pa : 0 < α) (pb : 0 < β) (pg : 0 ≤ γ)
    (L : ∀ x, γ * ⟪v,x⟫ = α * ⟪u,x⟫ + β * ⟪w,x⟫) :
    prob u w = prob u v + prob v w := by
  rw [prob_int,prob_int,prob_int,← integral_add (test_int _ _) (test_int _ _)]
  apply integral_congr_ae
  filter_upwards [avoid hu,avoid hv,avoid hw] with x a b c
  exact split_sign a b c pa pb pg (L x)

#print axioms prob_add

end WinterGauss
end
end

/- Source file Formal/Lean/WinterGaussArcs.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace WinterGauss
set_option maxHeartbeats 850000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open Real

def ray (t : ℝ) : Plane := WithLp.toLp 2 ![cos t,sin t]

theorem dot_ray (s t : ℝ) : ⟪ray s,ray t⟫ = cos (s-t) := by
  simp only [ray,PiLp.inner_apply,Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one,Real.inner_apply,cos_sub]

theorem ray_unit (s : ℝ) : ‖ray s‖ = 1 := by
  have E := dot_ray s s
  rw [real_inner_self_eq_norm_sq,sub_self,cos_zero] at E
  nlinarith [norm_nonneg (ray s)]

theorem ray_ne (s : ℝ) : ray s ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [ray_unit]; exact one_ne_zero)

/-- For angles within a semicircle, the relation also includes antipodal endpoints. -/
theorem arc_relation (s t : ℝ) (x : Plane) :
    sin (s+t) * ⟪ray s,x⟫ = sin t * ⟪ray 0,x⟫ + sin s * ⟪ray (s+t),x⟫ := by
  simp only [ray,PiLp.inner_apply,Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one,Real.inner_apply,sin_add,cos_add,cos_zero,sin_zero]
  linear_combination sin t * x 0 * (cos_sq_add_sin_sq s)

def arc (t : ℝ) := prob (ray 0) (ray t)

theorem arc_zero : arc 0 = 0 := by
  have e : {x : Plane | ⟪ray 0,x⟫ * ⟪ray 0,x⟫ < 0} = ∅ :=
    eq_empty_of_forall_notMem fun x => not_lt.mpr (mul_self_nonneg ⟪ray 0,x⟫)
  rw [arc,prob,e,measureReal_empty]

theorem arc_pi : arc π = 1 := by
  have inv : ray π = -ray 0 := by
    ext i
    fin_cases i <;> simp [ray]
  rw [arc,prob,inv]
  have e : {x : Plane | ⟪ray 0,x⟫ * ⟪-ray 0,x⟫ < 0} =ᵐ[stdGaussian Plane] univ := by
    filter_upwards [avoid (ray_ne 0)] with x hx
    simp only [mem_univ,iff_true,inner_neg_left,mul_neg,neg_lt_zero]
    exact mul_self_pos.mpr hx
  rw [measureReal_congr e,probReal_univ]

theorem arc_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s+t ≤ π) :
    arc (s+t) = arc s + arc t := by
  rcases hs.eq_or_lt with rfl|hs
  · rw [arc_zero,zero_add,zero_add]
  rcases ht.eq_or_lt with rfl|ht
  · rw [arc_zero,add_zero,add_zero]
  have u := sin_pos_of_pos_of_lt_pi ht (show t < π by linarith)
  have v := sin_pos_of_pos_of_lt_pi hs (show s < π by linarith)
  have w := sin_nonneg_of_nonneg_of_le_pi (add_nonneg hs.le ht.le) h
  have rot : prob (ray s) (ray (s+t)) = prob (ray 0) (ray t) := by
    apply gram_prob (by rw [ray_unit,ray_unit]) (by rw [ray_unit,ray_unit])
    rw [dot_ray,dot_ray,show s-(s+t) = 0-t by ring]
  unfold arc
  rw [prob_add (ray_ne 0) (ray_ne s) (ray_ne (s+t)) u v w (arc_relation s t),rot]

#print axioms arc_add
#print axioms arc_pi

end WinterGauss
end
end

/- Source file Formal/Lean/WinterGaussLinear.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace WinterGauss
set_option maxHeartbeats 850000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open Real

theorem arc_nonneg (t : ℝ) : 0 ≤ arc t := ENNReal.toReal_nonneg

theorem complementary {t : ℝ} (ht : 0 ≤ t) (h : t ≤ π) :
    arc (π-t) = 1 - arc t := by
  have E := arc_add ht (sub_nonneg.mpr h) (by linarith)
  rw [add_sub_cancel,arc_pi] at E
  linarith

def err (t : ℝ) := arc t - t / π

theorem err_double {t : ℝ} (ht : 0 ≤ t) (h : t+t ≤ π) :
    |err (t+t)| = 2 * |err t| := by
  have d : err (t+t) = 2 * err t := by
    rw [err,err,arc_add ht ht h]
    ring
  rw [d,abs_mul,abs_of_pos two_pos]

theorem err_step {t : ℝ} (ht : 0 ≤ t) (h : t ≤ π) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ π ∧ |err u| = 2 * |err t| := by
  by_cases a : t+t ≤ π
  · exact ⟨_,add_nonneg ht ht,a,err_double ht a⟩
  have b : 0 ≤ π-t := sub_nonneg.mpr h
  have c : π-t + (π-t) ≤ π := by linarith
  refine ⟨_,add_nonneg b b,c,?_⟩
  have e : err (π-t) = -err t := by
    rw [err,err,complementary ht h,sub_div,div_self Real.pi_ne_zero]
    ring
  rw [err_double b c,e,abs_neg]

theorem err_bound (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (h : t ≤ π) :
    ((n:ℝ)+1) * |err t| ≤ 1 := by
  induction n generalizing t with
  | zero =>
    have H := arc_nonneg (π-t)
    rw [complementary ht h] at H
    simp only [Nat.cast_zero,zero_add,one_mul,err]
    have p := div_nonneg ht pi_pos.le
    have q := (div_le_one pi_pos).mpr h
    exact abs_le.mpr ⟨by linarith [arc_nonneg t],by linarith⟩
  | succ n ih =>
    obtain ⟨u,hu,le,D⟩ := err_step ht h
    have E := ih hu le
    rw [D] at E
    rw [Nat.cast_succ]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (abs_nonneg (err t))]

/-- Additivity and the two endpoint masses determine the angular probability. -/
theorem arc_linear {t : ℝ} (ht : 0 ≤ t) (h : t ≤ π) : arc t = t / π := by
  by_contra ne
  have p : 0 < |err t| := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / |err t|)
  have b := (div_lt_iff₀ p).mp hn
  linarith [err_bound n ht h]

#print axioms arc_linear

end WinterGauss
end
end

/- Source file Formal/Lean/WinterGaussAngle.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace WinterGauss
set_option maxHeartbeats 850000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open Real
variable {u v : E}

def unit (u : E) := ‖u‖⁻¹ • u

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_unit (hu : u ≠ 0) : ‖unit u‖ = 1 := by
  rw [unit,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem unit_inner (u v : E) : ⟪unit u,unit v⟫ = ⟪u,v⟫ / (‖u‖ * ‖v‖) := by
  rw [unit,unit,real_inner_smul_left,real_inner_smul_right,div_eq_inv_mul,mul_inv]
  ring

omit [BorelSpace E] in
theorem unit_prob (hu : u ≠ 0) (hv : v ≠ 0) :
    prob (unit u) (unit v) = prob u v := by
  have p := mul_pos (inv_pos.mpr (norm_pos_iff.mpr hu)) (inv_pos.mpr (norm_pos_iff.mpr hv))
  unfold prob
  apply congrArg ((stdGaussian E).real)
  ext x
  simp only [mem_ofPred_eq,unit,real_inner_smul_left]
  rw [mul_mul_mul_comm]
  exact ⟨fun h => lt_of_not_ge fun h' => h.not_ge (mul_nonneg p.le h'),
    mul_neg_of_pos_of_neg p⟩

/-- Probability of opposite strict signs, without an independence or
non-collinearity hypothesis. The angle lies in [0,π]. -/
theorem opposite (hu : u ≠ 0) (hv : v ≠ 0) :
    (stdGaussian E).real {x | ⟪u,x⟫ * ⟪v,x⟫ < 0} =
      Real.arccos (⟪u,v⟫ / (‖u‖ * ‖v‖)) / Real.pi := by
  let c := ⟪u,v⟫ / (‖u‖ * ‖v‖)
  have hc : |c| ≤ 1 := by
    have H := abs_real_inner_le_norm (unit u) (unit v)
    rwa [unit_inner,norm_unit hu,norm_unit hv,one_mul] at H
  have e : ⟪unit u,unit v⟫ = ⟪ray 0,ray (arccos c)⟫ := by
    rw [unit_inner,dot_ray,zero_sub,cos_neg,cos_arccos (abs_le.mp hc).1 (abs_le.mp hc).2]
  have h := gram_prob ((norm_unit hu).trans (ray_unit 0).symm)
    ((norm_unit hv).trans (ray_unit (arccos c)).symm) e
  exact (unit_prob hu hv).symm.trans (h.trans
    (arc_linear (arccos_nonneg c) (arccos_le_pi c)))

#print axioms opposite

end WinterGauss
end
end
