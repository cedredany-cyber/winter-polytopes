module
/- Lean module port of Daniel Kanaan, Winter supplement 1.0.0.
   Imports and visibility changed for Lean 4.36.0. -/
public import Formal.Review
public import Mathlib.Analysis.Normed.Affine.MazurUlam

@[expose] public section

open Set WinterEndpoint
open scoped RealInnerProductSpace
noncomputable section
namespace WinterAppui
set_option maxHeartbeats 1300000

variable {V E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {P : V → E} {Q : V → F}

/-- The labelled points regarded as points of their own affine span. -/
def affinePt (P : V → E) (i : V) : affineSpan ℝ (range P) :=
  ⟨P i,mem_affineSpan ℝ (mem_range_self i)⟩

private def graphSpan (P : V → E) (Q : V → F) :=
  affineSpan ℝ (range (fun i => (P i,Q i)))

/-- The equality of centered inner products is affine in the first
point, with the origin and second point held fixed. -/
private theorem extend_gram {o x y : E × F} (hx : x ∈ graphSpan P Q)
    (h : ∀ i, gram o (P i,Q i) y) : gram o x y := by
  refine affineSpan_induction (p:=fun z => gram o z y) hx ?_ ?_
  · rintro _ ⟨i,rfl⟩
    exact h i
  intro c u v w hu hv hw
  change gram o (c • (u-v) + w) y
  have shift {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] (a b d e : G) :
      c • (a-b) + d - e = c • ((a-e)-(b-e)) + (d-e) := by
    rw [sub_sub_sub_cancel_right,add_sub_assoc]
  unfold gram at *
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,
    shift,inner_add_left,real_inner_smul_left,inner_sub_left,hu,hv,hw]

variable [Nonempty V]

/-- Every pair in the affine span of the labelled graph has equal
distances in the first and second projections. -/
private theorem graph_dist (D : ∀ i j, dist (P i) (P j) = dist (Q i) (Q j))
    {x y : E × F} (hx : x ∈ graphSpan P Q) (hy : y ∈ graphSpan P Q) :
    dist x.1 y.1 = dist x.2 y.2 := by
  let k := Classical.arbitrary V
  let o := (P k,Q k)
  simp only [dist_eq_norm] at D
  have gen (i j) : gram o (P i,Q i) (P j,Q j) := by
    have pe := norm_sub_sq_real (P i-P k) (P j-P k)
    have qe := norm_sub_sq_real (Q i-Q k) (Q j-Q k)
    rw [sub_sub_sub_cancel_right,D,D,D] at pe
    rw [sub_sub_sub_cancel_right] at qe
    change ⟪P i-P k,P j-P k⟫ = ⟪Q i-Q k,Q j-Q k⟫
    linarith
  have both {u v : E × F} (hu : u ∈ graphSpan P Q) (hv : v ∈ graphSpan P Q) :
      gram o u v :=
    extend_gram hu fun i => gram.swap (extend_gram hv fun j => gen j i)
  have hh {u : E × F} (hu : u ∈ graphSpan P Q) : ‖u.1-o.1‖^2 = ‖u.2-o.2‖^2 := by
    rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq]
    exact both hu hu
  rw [dist_eq_norm,dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have pe := norm_sub_sq_real (x.1-o.1) (y.1-o.1)
  have qe := norm_sub_sq_real (x.2-o.2) (y.2-o.2)
  have eq := both hx hy
  unfold gram at eq
  rw [sub_sub_sub_cancel_right,hh hx,hh hy,eq] at pe
  rw [sub_sub_sub_cancel_right] at qe
  exact pe.trans qe.symm

/-- The spanning labels determine any affine isometry between the spans. -/
theorem affine_unique {T U : affineSpan ℝ (range P) ≃ᵃⁱ[ℝ] affineSpan ℝ (range Q)}
    (h : ∀ i, T (affinePt P i) = U (affinePt P i)) : T = U := by
  have eq : T.toAffineEquiv = U.toAffineEquiv := by
    apply AffineEquiv.ext_on (affineSpan_coe_preimage_eq_top (k:=ℝ) (range P))
    intro x hx
    obtain ⟨i,hi⟩ := hx
    have xi : affinePt P i = x := Subtype.ext hi
    rw [←xi]
    exact h i
  apply AffineIsometryEquiv.ext
  intro x
  exact DFunLike.congr_fun eq x

/-- Labelled distance data determine a unique affine isometry of the
affine spans, even for infinite families and different ambient dimensions. -/
theorem affine_extension (D : ∀ i j, dist (P i) (P j) = dist (Q i) (Q j)) :
    ∃! T : affineSpan ℝ (range P) ≃ᵃⁱ[ℝ] affineSpan ℝ (range Q),
      ∀ i, T (affinePt P i) = affinePt Q i := by
  have hP : (LinearMap.fst ℝ E F).toAffineMap '' (graphSpan P Q : Set (E × F)) =
      (affineSpan ℝ (range P) : Set E) := by
    unfold graphSpan
    rw [←AffineSubspace.coe_map,AffineSubspace.map_span,←range_comp]
    rfl
  have hQ : (LinearMap.snd ℝ E F).toAffineMap '' (graphSpan P Q : Set (E × F)) =
      (affineSpan ℝ (range Q) : Set F) := by
    unfold graphSpan
    rw [←AffineSubspace.coe_map,AffineSubspace.map_span,←range_comp]
    rfl
  have first : ∀ x : affineSpan ℝ (range P), ∃ y : affineSpan ℝ (range Q),
      ((x:E),(y:F)) ∈ graphSpan P Q := by
    intro x
    have mem : (x:E) ∈ (LinearMap.fst ℝ E F).toAffineMap '' (graphSpan P Q : Set (E × F)) :=
      hP.symm ▸ x.property
    obtain ⟨⟨a,b⟩,h,r⟩ := mem
    change a = (x:E) at r
    subst a
    have hb : b ∈ (affineSpan ℝ (range Q) : Set F) := by
      rw [←hQ]
      exact ⟨_,h,rfl⟩
    exact ⟨⟨b,hb⟩,h⟩
  choose T h using first
  have agrees (x : affineSpan ℝ (range P)) (y : affineSpan ℝ (range Q))
      (hc : ((x:E),(y:F)) ∈ graphSpan P Q) : T x = y := by
    apply Subtype.ext
    apply dist_eq_zero.mp
    exact (graph_dist D (h x) hc).symm.trans (dist_self _)
  have surj : Function.Surjective T := by
    intro y
    have mem : (y:F) ∈ (LinearMap.snd ℝ E F).toAffineMap '' (graphSpan P Q : Set (E × F)) :=
      hQ.symm ▸ y.property
    obtain ⟨⟨a,b⟩,hc,r⟩ := mem
    change b = (y:F) at r
    subst b
    have ha : a ∈ (affineSpan ℝ (range P) : Set E) := by
      rw [←hP]
      exact ⟨_,hc,rfl⟩
    exact ⟨⟨a,ha⟩,agrees _ y hc⟩
  have iso : Isometry T :=
    Isometry.of_dist_eq fun x y => (graph_dist D (h x) (h y)).symm
  let e : affineSpan ℝ (range P) ≃ᵢ affineSpan ℝ (range Q) :=
    ⟨Equiv.ofBijective T ⟨iso.injective,surj⟩,iso⟩
  have labels (i : V) : e.toRealAffineIsometryEquiv (affinePt P i) = affinePt Q i :=
    agrees (affinePt P i) (affinePt Q i) (mem_affineSpan ℝ (mem_range_self i))
  exact ⟨e.toRealAffineIsometryEquiv,labels,fun _ hu =>
    affine_unique (fun i => (hu i).trans (labels i).symm)⟩

/-- Winter's hypotheses imply a unique affine isometry of the spans
respecting every label. Neither list has to span its ambient space. -/
theorem all_dimensions_affine [Fintype V] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [MeasurableSpace F]
    [BorelSpace F] [FiniteDimensional ℝ F]
    (iP : Function.Injective P) (iQ : Function.Injective Q)
    (eP : (convexHull ℝ (range P)).extremePoints ℝ = range P)
    (eQ : (convexHull ℝ (range Q)).extremePoints ℝ = range Q)
    (edges : ∀ i j, IsEdge P i j ↔ IsEdge Q i j)
    (len : ∀ i j, IsEdge P i j → dist (P i) (P j) = dist (Q i) (Q j))
    (ang : ∀ i, angle P i = angle Q i) :
    ∃! T : affineSpan ℝ (range P) ≃ᵃⁱ[ℝ] affineSpan ℝ (range Q),
      ∀ i, T (affinePt P i) = affinePt Q i :=
  affine_extension (WinterReview.all_dimensions iP iQ eP eQ edges len ang).1

/-- Include the entire convex hull in its affine span. -/
def polyInSpan (P : V → E) (x : poly P) : affineSpan ℝ (range P) :=
  ⟨x,convexHull_subset_affineSpan (𝕜:=ℝ) (range P) x.property⟩

omit [Nonempty V] in
private theorem eq_of_label_dist {x y : E} (hx : x ∈ affineSpan ℝ (range P))
    (h : ∀ i, dist (P i) x = dist (P i) y) : x = y := by
  have eq : 2*⟪x,x-y⟫ = ‖x‖^2 - ‖y‖^2 := by
    refine affineSpan_induction (p:=fun z => 2*⟪z,x-y⟫ = ‖x‖^2 - ‖y‖^2) hx ?_ ?_
    · rintro _ ⟨i,rfl⟩
      have e := congrArg (fun r : ℝ => r^2) (h i)
      simp only [dist_eq_norm,norm_sub_sq_real] at e
      rw [inner_sub_right]
      linarith
    intro c u v w hu hv hw
    change 2*⟪c • (u-v)+w,x-y⟫ = _
    rw [inner_add_left,real_inner_smul_left,inner_sub_left]
    have uv : ⟪u,x-y⟫ = ⟪v,x-y⟫ := by linarith
    simpa only [uv,sub_self,mul_zero,zero_add] using hw
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at eq
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_sub_sq_real x y]

/-- Every label-preserving isometry of convex hulls is the restriction
of the label-preserving affine isometry between their affine spans. -/
theorem affine_restricts
    {T : affineSpan ℝ (range P) ≃ᵃⁱ[ℝ] affineSpan ℝ (range Q)}
    (ht : ∀ i, T (affinePt P i) = affinePt Q i)
    {U : poly P ≃ᵢ poly Q} (hu : ∀ i, U (pt P i) = pt Q i) (x : poly P) :
    T (polyInSpan P x) = polyInSpan Q (U x) := by
  apply Subtype.ext
  apply eq_of_label_dist (T (polyInSpan P x)).property
  intro i
  have a := T.dist_map (affinePt P i) (polyInSpan P x)
  have d := U.dist_eq (pt P i) x
  rw [ht] at a
  rw [hu] at d
  exact a.trans d.symm

#print axioms affine_restricts
#print axioms affine_unique
#print axioms affine_extension
#print axioms all_dimensions_affine
end WinterAppui
