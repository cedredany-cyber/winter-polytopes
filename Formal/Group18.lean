module
/- Daniel Kanaan, Winter Lean supplement 1.0.0. Lean module port.
   Files grouped in sections. Imports and visibility adapted for Lean 4.36.0. -/
public import Formal.Group17
public import Formal.Group13

@[expose] public section

/- Source file Formal/Lean/WinterWeightNorm.lean -/
section
open Set Filter Topology MeasureTheory ProbabilityTheory WinterBridge WinterCurtain WinterWedge
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace WinterHilbert
set_option maxHeartbeats 1150000
variable {X F : Type} [MeasurableSpace X] {μ σ : Measure X}

/-- A finite density bound. The inverse bound is taken separately. -/
def Dom (μ σ : Measure X) := ∃ c : ℝ≥0∞, c ≠ ∞ ∧ μ ≤ c • σ

theorem Dom.ac (h : Dom μ σ) : μ ≪ σ :=
  Measure.absolutelyContinuous_of_le_smul h.choose_spec.2

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

def change (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Dom μ σ) : Lp F 2 σ →L[ℝ] Lp F 2 μ :=
  Lp.LpToLpOfMeasureLeSMul h.choose_spec.1 h.choose_spec.2

theorem change_ae (h : Dom μ σ) (f : Lp F 2 σ) : change F h f =ᵐ[μ] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul h.choose_spec.1 h.choose_spec.2 f

theorem change_change (h : Dom μ σ) (g : Dom σ μ) (f : Lp F 2 σ) :
    change F g (change F h f) = f := by
  apply Lp.ext
  exact (change_ae g _).trans (g.ac.ae_eq (change_ae h f))

def exchange (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Dom μ σ) (g : Dom σ μ) : Lp F 2 σ ≃L[ℝ] Lp F 2 μ where
  toLinearMap := (change F h).toLinearMap
  invFun := change F g
  left_inv := change_change h g
  right_inv := change_change g h
  continuous_toFun := (change F h).continuous
  continuous_invFun := (change F g).continuous

variable {V W : Type} [Fintype V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

def weighted (r : V → W) (b : V → ℝ) (i j : V) (n t : ℕ) :=
  (ν r b i j n).restrict (box W t)

instance weighted_finite (r : V → W) (b : V → ℝ) (i j : V) (n t : ℕ) :
    IsFiniteMeasure (weighted r b i j n t) := by
  let _ := finite_weight r b i j n
  unfold weighted
  infer_instance

theorem comparable (r : V → W) (b : V → ℝ) (i j : V) (n t : ℕ) :
    Dom (weighted r b i j n t) (flat W t) ∧ Dom (flat W t) (weighted r b i j n t) := by
  let w := density r b i j n
  let ρ := fun x => ENNReal.ofReal (w x)
  have hc : Continuous w := density_cont _ _ _ _ _
  have pos : ∀ x, 0 < w x := density_pos _ _ _ _ _
  have m : MeasurableSet (box W t) := (cubeExhaust W).meas t
  have nempty : (box W t).Nonempty := ⟨0,fun k => by simp;positivity⟩
  have law : weighted r b i j n t = (flat W t).withDensity ρ := by
    rw [weighted,nu_law,restrict_withDensity m]
    rfl
  have ae : ∀ᵐ x ∂flat W t, x ∈ box W t := ae_restrict_mem m
  rw [law]
  constructor
  · obtain ⟨y,_,hy⟩ := (box_compact t).exists_isMaxOn nempty hc.continuousOn
    refine ⟨ρ y,ENNReal.ofReal_ne_top,?_⟩
    rw [←withDensity_const]
    apply withDensity_mono
    filter_upwards [ae] with x hx
    exact ENNReal.ofReal_le_ofReal (hy hx)
  obtain ⟨y,_,hy⟩ := (box_compact t).exists_isMinOn nempty hc.continuousOn
  have ny := (ENNReal.ofReal_pos.mpr (pos y)).ne'
  refine ⟨(ρ y)⁻¹,ENNReal.inv_ne_top.mpr ny,?_⟩
  rw [←withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr ny)]
  refine (withDensity_one (μ:=flat W t)).symm.le.trans (withDensity_mono ?_)
  filter_upwards [ae] with x hx
  change 1 ≤ (ρ y)⁻¹ * ρ x
  exact (ENNReal.inv_mul_cancel ny ENNReal.ofReal_ne_top).symm.le.trans
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal (hy hx)) _)

def toWeighted (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : V → W) (b : V → ℝ) (i j : V) (n t : ℕ) :
    Lp F 2 (flat W t) ≃L[ℝ] Lp F 2 (weighted r b i j n t) :=
  exchange F (comparable r b i j n t).1 (comparable r b i j n t).2

theorem toWeighted_ae (r : V → W) (b : V → ℝ) (i j : V) (n t : ℕ)
    (u : Lp F 2 (flat W t)) :
    toWeighted F r b i j n t u =ᵐ[weighted r b i j n t] u :=
  change_ae (comparable r b i j n t).1 u

#print axioms comparable
#print axioms exchange
#print axioms toWeighted_ae
end WinterHilbert
end
end

/- Source file Formal/Lean/WinterDifferenceSpace.lean -/
section
open Set Filter Topology MeasureTheory WinterStar
open scoped RealInnerProductSpace
noncomputable section
namespace WinterHilbert
set_option maxHeartbeats 1300000
variable {V E Z : Type} [Fintype E] [Fintype V] [Nonempty V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {A : E → Type} [∀ u, NormedAddCommGroup (A u)] [∀ u, NormedSpace ℝ (A u)]
    {e f : E → V}

/-- One orientation for each unordered pair. The individual changes of
measure may differ from one component to the next. -/
def diff (e f : E → V) (L : ∀ u, Z ≃L[ℝ] A u) : (V → Z) →L[ℝ] PiLp 2 A :=
  (PiLp.continuousLinearEquiv 2 ℝ A).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun u => (L u).toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : V => Z) (e u) -
       ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : V => Z) (f u)))

omit [Nonempty V] [Fintype E] [Fintype V] in
theorem diff_apply (e f : E → V) (L : ∀ u, Z ≃L[ℝ] A u) (x : V → Z) (u : E) :
    diff e f L x u = L u (x (e u) - x (f u)) := rfl

variable (L : ∀ u, Z ≃L[ℝ] A u)

/- Continuous recovery of any oriented potential difference. -/
omit [Nonempty V] [Fintype E] [Fintype V] in
theorem read_exists (h : Edges e f) (i j : V) :
    ∃ B : PiLp 2 A →L[ℝ] Z, ∀ x : V → Z, B (diff e f L x) = x i - x j := by
  by_cases ij : i = j
  · exact ⟨0,fun _ => by simp [ij]⟩
  obtain ⟨u,or,_⟩ := h.once i j ij
  let T := (L u).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.proj u).comp (PiLp.continuousLinearEquiv 2 ℝ A).toContinuousLinearMap)
  have ht (x : V → Z) : T (diff e f L x) = x (e u)-x (f u) :=
    (L u).symm_apply_apply _
  rcases or with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨T,ht⟩
  · exact ⟨-T,fun x => by rw [neg_apply,ht,neg_sub]⟩

def space (e f : E → V) (L : ∀ u, Z ≃L[ℝ] A u) := (diff e f L).range

omit [Fintype V] in
theorem closed (h : Edges e f) : IsClosed (space e f L : Set (PiLp 2 A)) := by
  let j := Classical.arbitrary V
  choose B hb using fun i => read_exists L h i j
  let R : PiLp 2 A →L[ℝ] (V → Z) := ContinuousLinearMap.pi B
  have eq : (space e f L : Set (PiLp 2 A)) = {y | diff e f L (R y) = y} := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      change diff e f L (R (diff e f L x)) = diff e f L x
      ext u
      rw [diff_apply,diff_apply]
      change L u (B (e u) _ - B (f u) _) = _
      rw [hb,hb,sub_sub_sub_cancel_right]
    · exact fun hy => ⟨R y,hy⟩
  rw [eq]
  exact isClosed_eq ((diff e f L).continuous.comp R.continuous) continuous_id

omit [Fintype V] in
theorem complete [∀ u, CompleteSpace (A u)] (h : Edges e f) :
    CompleteSpace (space e f L) := by
  have := closed L h
  exact IsClosed.completeSpace_coe

def realize (e f : E → V) (L : ∀ u, Z ≃L[ℝ] A u) : (V → Z) →L[ℝ] space e f L :=
  (diff e f L).rangeRestrict

omit [Nonempty V] [Fintype E] [Fintype V] in
theorem onto (e f : E → V) : Function.Surjective (realize e f L) := by
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

omit [Nonempty V] [Fintype E] [Fintype V] in
theorem dense (e f : E → V) {S : Set (V → Z)} (d : Dense S) :
    Dense (realize e f L '' S) :=
  (onto L e f).denseRange.dense_image (realize e f L).continuous d

variable {B : E → Type} [∀ u, NormedAddCommGroup (B u)] [∀ u, NormedSpace ℝ (B u)]
    (M : ∀ u, Z ≃L[ℝ] B u)

def transport (L : ∀ u, Z ≃L[ℝ] A u) (M : ∀ u, Z ≃L[ℝ] B u) :
    PiLp 2 A ≃L[ℝ] PiLp 2 B :=
  ((PiLp.continuousLinearEquiv 2 ℝ A).trans
    (ContinuousLinearEquiv.piCongrRight (fun u => (L u).symm.trans (M u)))).trans
      (PiLp.continuousLinearEquiv 2 ℝ B).symm

omit [Nonempty V] [Fintype E] [Fintype V] in
theorem transport_diff (e f : E → V) (x : V → Z) :
    transport L M (diff e f L x) = diff e f M x := by
  ext u
  change M u ((L u).symm (L u _)) = _
  rw [(L u).symm_apply_apply]
  rfl

def switch (e f : E → V) (L : ∀ u, Z ≃L[ℝ] A u) (M : ∀ u, Z ≃L[ℝ] B u) :
    space e f L →L[ℝ] space e f M :=
  ((transport L M).toContinuousLinearMap.comp (space e f L).subtypeL).codRestrict
    (space e f M) (by
      rintro ⟨_,x,rfl⟩
      exact ⟨x,(transport_diff L M e f x).symm⟩)

omit [Nonempty V] [Fintype E] [Fintype V] in
theorem switch_realize (e f : E → V) (x : V → Z) :
    switch e f L M (realize e f L x) = realize e f M x :=
  Subtype.ext (transport_diff L M e f x)

def sameSpace (e f : E → V) (L : ∀ u, Z ≃L[ℝ] A u) (M : ∀ u, Z ≃L[ℝ] B u) :
    space e f L ≃L[ℝ] space e f M where
  toLinearMap := (switch e f L M).toLinearMap
  invFun := switch e f M L
  left_inv := by
    intro x
    obtain ⟨y,rfl⟩ := onto L e f x
    exact (congrArg (switch e f M L) (switch_realize L M e f y)).trans (switch_realize M L e f y)
  right_inv := by
    intro x
    obtain ⟨y,rfl⟩ := onto M e f x
    exact (congrArg (switch e f L M) (switch_realize M L e f y)).trans (switch_realize L M e f y)
  continuous_toFun := (switch e f L M).continuous
  continuous_invFun := (switch e f M L).continuous

#print axioms closed
#print axioms complete
#print axioms dense
#print axioms sameSpace
end WinterHilbert
end
end

/- Source file Formal/Lean/WinterCubeSpaces.lean -/
section
open Set Filter Topology MeasureTheory ProbabilityTheory WinterBridge WinterStar
open scoped RealInnerProductSpace
noncomputable section
namespace WinterHilbert
set_option maxHeartbeats 1450000

structure Cube (V E W : Type) where
  r : V → W
  b : V → ℝ
  n : ℕ
  t : ℕ
  e : E → V
  f : E → V
  pairs : Edges e f

namespace Cube
variable {V E W F : Type} [Fintype V] [Nonempty V] [Fintype E]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    (D : Cube V E W)

def μ (u : E) := weighted D.r D.b (D.e u) (D.f u) D.n D.t

instance finite (u : E) : IsFiniteMeasure (D.μ u) :=
  weighted_finite _ _ _ _ _ _

abbrev Z (F : Type) [NormedAddCommGroup F] := Lp F 2 (flat W D.t)
abbrev A (F : Type) [NormedAddCommGroup F] (u : E) := Lp F 2 (D.μ u)

def L (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (u : E) :
    D.Z F ≃L[ℝ] D.A F u := toWeighted F D.r D.b (D.e u) (D.f u) D.n D.t

def idL (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (_ : E) :
    D.Z F ≃L[ℝ] D.Z F := ContinuousLinearEquiv.refl ℝ _

abbrev H (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  ↥(space D.e D.f (D.L F))

abbrev U (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  ↥(space D.e D.f (D.idL F))

instance hilbert (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    CompleteSpace (D.H F) := complete (D.L F) D.pairs

instance ordinary (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    CompleteSpace (D.U F) := complete (D.idL F) D.pairs

def X (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] : D.H F ≃L[ℝ] D.U F :=
  sameSpace D.e D.f (D.L F) (D.idL F)

def pack (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (V → D.Z F) →L[ℝ] D.H F := realize D.e D.f (D.L F)

variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [Fintype E] in
theorem pack_ae (x : V → D.Z F) (u : E) :
    (D.pack F x).val u =ᵐ[D.μ u] fun y => x (D.e u) y - x (D.f u) y := by
  refine (toWeighted_ae D.r D.b (D.e u) (D.f u) D.n D.t _).trans ?_
  exact (comparable D.r D.b (D.e u) (D.f u) D.n D.t).1.ac.ae_eq (Lp.coeFn_sub _ _)

omit [Fintype E] in
theorem X_pack (x : V → D.Z F) (u : E) :
    (D.X F (D.pack F x)).val u = x (D.e u)-x (D.f u) := by
  have eq : D.X F (D.pack F x) = realize D.e D.f (D.idL F) x :=
    switch_realize (D.L F) (D.idL F) D.e D.f x
  rw [eq]
  rfl

theorem X_inner (x y : V → D.Z F) :
    ⟪D.X F (D.pack F x),D.X F (D.pack F y)⟫ =
      ∑ u, ⟪x (D.e u)-x (D.f u),y (D.e u)-y (D.f u)⟫ := by
  change ⟪(D.X F (D.pack F x)).val,(D.X F (D.pack F y)).val⟫ = _
  rw [PiLp.inner_apply]
  simp only [X_pack]

theorem pack_inner (x y : V → D.Z F) :
    ⟪D.pack F x,D.pack F y⟫ =
      ∑ u, ∫ z, ⟪x (D.e u) z-x (D.f u) z,y (D.e u) z-y (D.f u) z⟫ ∂D.μ u := by
  change ⟪(D.pack F x).val,(D.pack F y).val⟫ = _
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [D.pack_ae x u,D.pack_ae y u] with z hx hy
  rw [hx,hy]

theorem pack_sq (x : V → D.Z F) :
    ‖D.pack F x‖^2 = ∑ u, ∫ z, ‖x (D.e u) z-x (D.f u) z‖^2 ∂D.μ u := by
  rw [←real_inner_self_eq_norm_sq,pack_inner]
  simp only [real_inner_self_eq_norm_sq]

#print axioms hilbert
#print axioms X
#print axioms X_inner
#print axioms pack_inner
#print axioms pack_sq
end Cube
end WinterHilbert
end
end

/- Source file Formal/Lean/WinterCubeCost.lean -/
section
open Set Filter Topology MeasureTheory ProbabilityTheory WinterBridge WinterStar WinterVariation
open scoped RealInnerProductSpace
noncomputable section
namespace WinterHilbert.Cube
set_option maxHeartbeats 1650000
variable {V E W F : Type} [Fintype V] [Nonempty V] [Fintype E]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    (D : Cube V E W)

variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [Fintype V] [Nonempty V] [Fintype E] [InnerProductSpace ℝ F] in
theorem mem {u : W → F} (h : Continuous u) :
    MemLp u 2 (flat W D.t) :=
  (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mpr
    (ContinuousOn.integrableOn_compact (μ:=volume) (box_compact D.t)
      (h.norm.pow 2).continuousOn)

def take {U : V → W → F} (h : ∀ i, Continuous (U i)) : V → D.Z F :=
  fun i => (D.mem (h i)).toLp (U i)

def fields {U : V → W → F} (h : ∀ i, Continuous (U i)) : D.H F :=
  D.pack F (D.take h)

omit [Fintype E] [InnerProductSpace ℝ F] in
theorem take_ae {U : V → W → F} (h : ∀ i, Continuous (U i)) (i : V) (u : E) :
    D.take h i =ᵐ[D.μ u] U i :=
  (comparable D.r D.b (D.e u) (D.f u) D.n D.t).1.ac.ae_eq (D.mem (h i)).coeFn_toLp

omit [Fintype E] in
theorem fields_ae {U : V → W → F} (h : ∀ i, Continuous (U i)) (u : E) :
    (D.fields h).val u =ᵐ[D.μ u] fun y => U (D.e u) y - U (D.f u) y := by
  refine (D.pack_ae (D.take h) u).trans ?_
  filter_upwards [D.take_ae h (D.e u) u,D.take_ae h (D.f u) u] with y hy hz
  rw [hy,hz]

theorem fields_inner {U T : V → W → F}
    (h : ∀ i, Continuous (U i)) (k : ∀ i, Continuous (T i)) :
    ⟪D.fields h,D.fields k⟫ =
      ∑ u, ∫ z, ⟪U (D.e u) z-U (D.f u) z,T (D.e u) z-T (D.f u) z⟫ ∂D.μ u := by
  change ⟪(D.fields h).val,(D.fields k).val⟫ = _
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [D.fields_ae h u,D.fields_ae k u] with z hx hy
  rw [hx,hy]

theorem fields_sq {U : V → W → F} (h : ∀ i, Continuous (U i)) :
    ‖D.fields h‖^2 = ∑ u, ∫ z, ‖U (D.e u) z-U (D.f u) z‖^2 ∂D.μ u := by
  rw [←real_inner_self_eq_norm_sq,fields_inner]
  simp only [real_inner_self_eq_norm_sq]

def K : (V → ℝ) →ₗ[ℝ] D.H ℝ :=
  (D.pack ℝ).toLinearMap.comp (LinearMap.pi fun i =>
    (Lp.constₗ 2 (flat W D.t) ℝ).comp (LinearMap.proj i))

omit [Fintype E] in
theorem K_eq (c : V → ℝ) :
    D.K c = D.fields (U:=fun i _ => c i) (fun _ => continuous_const) := by
  change D.pack ℝ (fun i => (Lp.const 2 (flat W D.t)) (c i)) = _
  unfold fields take
  simp only [MemLp.toLp_const]

omit [Fintype E] in
theorem K_ae (c : V → ℝ) (u : E) :
    (D.K c).val u =ᵐ[D.μ u] fun _ => edge D.e D.f c u := by
  rw [K_eq]
  exact D.fields_ae _ _

theorem target {U : V → W → ℝ} (h : ∀ i, Continuous (U i)) (c : V → ℝ) :
    (∑ u, ∫ x in box W D.t, (U (D.e u) x - U (D.f u) x + edge D.e D.f c u)^2
      ∂ν D.r D.b (D.e u) (D.f u) D.n) = ‖D.fields h + D.K c‖^2 := by
  let z := D.fields h + D.K c
  change _ = ‖z.val‖^2
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  have le : z.val u =ᵐ[D.μ u] fun y => U (D.e u) y - U (D.f u) y + edge D.e D.f c u := by
    refine (Lp.coeFn_add ((D.fields h).val u) ((D.K c).val u)).trans ?_
    exact (D.fields_ae h u).add (D.K_ae c u)
  apply integral_congr_ae
  filter_upwards [le] with y hy
  rw [hy,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

#print axioms fields_inner
#print axioms K_eq
#print axioms target
end WinterHilbert.Cube
end
end

/- Source file Formal/Lean/WinterCubeGradient.lean -/
section
open Set Filter Topology MeasureTheory ProbabilityTheory WinterBridge WinterStar WinterVariation
open scoped RealInnerProductSpace
noncomputable section
namespace WinterHilbert.Cube
set_option maxHeartbeats 1650000
variable {V E W : Type} [Fintype V] [Nonempty V] [Fintype E]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    (D : Cube V E W)

def nabla (f : W → ℝ) (x : W) := (InnerProductSpace.toDual ℝ W).symm (fderiv ℝ f x)

omit [MeasurableSpace W] [BorelSpace W] in
theorem nabla_cont {f : W → ℝ} (h : ContDiff ℝ 1 f) : Continuous (nabla f) :=
  (InnerProductSpace.toDual ℝ W).symm.continuous.comp (h.continuous_fderiv one_ne_zero)

omit [MeasurableSpace W] [BorelSpace W] in
theorem nabla_sub {f g : W → ℝ} (h : ContDiff ℝ 1 f) (k : ContDiff ℝ 1 g) (x : W) :
    nabla f x - nabla g x = nabla (fun y => f y-g y) x := by
  unfold nabla
  have a := (h.differentiable one_ne_zero x).hasFDerivAt
  have b := (k.differentiable one_ne_zero x).hasFDerivAt
  rw [(a.fun_sub b).fderiv,map_sub]

omit [MeasurableSpace W] [BorelSpace W] in
theorem nabla_energy (f : W → ℝ) (x : W) :
    ‖nabla f x‖^2 = WinterInterface.energy f x := by
  rw [nabla,(InnerProductSpace.toDual ℝ W).symm.norm_map]
  rfl

def gradient {U : V → W → ℝ} (h : ∀ i, ContDiff ℝ 1 (U i)) : D.H W :=
  D.fields (fun i => nabla_cont (h i))

theorem gradient_sq {U : V → W → ℝ} (h : ∀ i, ContDiff ℝ 1 (U i)) :
    (∑ u, ∫ x in box W D.t, WinterInterface.energy (fun y => U (D.e u) y - U (D.f u) y) x
      ∂ν D.r D.b (D.e u) (D.f u) D.n) = ‖D.gradient h‖^2 := by
  rw [gradient,fields_sq]
  simp only [nabla_sub (h _) (h _),nabla_energy]
  rfl

#print axioms nabla_sub
#print axioms gradient_sq
end WinterHilbert.Cube
end
end

/- Source file Formal/Lean/WinterCubeMultiplier.lean -/
section
open Set Filter Topology MeasureTheory WinterBridge
open scoped RealInnerProductSpace
noncomputable section
namespace WinterHilbert
set_option maxHeartbeats 1300000
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    (t : ℕ) {a : W → (W →L[ℝ] ℝ)} (ha : Continuous a)

include ha in
theorem multiplier_bound :
    ∃ M, ∀ᵐ x ∂flat W t, ∀ w : W, ‖a x w‖ ≤ M * ‖w‖ := by
  obtain ⟨M,hM⟩ := (box_compact (W:=W) t).exists_bound_of_continuousOn ha.continuousOn
  refine ⟨M,?_⟩
  have ae : ∀ᵐ x ∂flat W t, x ∈ box W t := ae_restrict_mem ((cubeExhaust W).meas t)
  filter_upwards [ae] with x hx w
  exact ((a x).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg w))

include ha in
theorem multiplier_mem (f : Lp W 2 (flat W t)) :
    MemLp (fun x => a x (f x)) 2 (flat W t) := by
  obtain ⟨M,hM⟩ := multiplier_bound t ha
  have h : Continuous (fun z : (W →L[ℝ] ℝ) × W => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  refine ((Lp.memLp f).norm.const_mul M).mono' ?_ (hM.mono fun x hx => hx (f x))
  exact h.comp_aestronglyMeasurable (ha.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable f))

def multLinear : Lp W 2 (flat W t) →ₗ[ℝ] Lp ℝ 2 (flat W t) where
  toFun f := (multiplier_mem t ha f).toLp _
  map_add' f g := by
    apply Lp.ext
    refine (multiplier_mem t ha (f+g)).coeFn_toLp.trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    filter_upwards [Lp.coeFn_add f g, (multiplier_mem t ha f).coeFn_toLp,
      (multiplier_mem t ha g).coeFn_toLp] with x h hf hg
    simp only [Pi.add_apply,h,hf,hg,map_add]
  map_smul' c f := by
    apply Lp.ext
    refine (multiplier_mem t ha (c • f)).coeFn_toLp.trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
    filter_upwards [Lp.coeFn_smul c f, (multiplier_mem t ha f).coeFn_toLp] with x h hf
    simp only [Pi.smul_apply,h,hf,map_smul,RingHom.id_apply]

def multiplier : Lp W 2 (flat W t) →L[ℝ] Lp ℝ 2 (flat W t) :=
  (multLinear t ha).mkContinuous (multiplier_bound t ha).choose (fun f => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(multiplier_bound t ha).choose_spec,(multiplier_mem t ha f).coeFn_toLp]
      with x hx hf
    exact (congrArg norm hf).le.trans (hx (f x)))

theorem multiplier_ae (f : Lp W 2 (flat W t)) :
    multiplier t ha f =ᵐ[flat W t] fun x => a x (f x) := (multiplier_mem t ha f).coeFn_toLp

#print axioms multiplier
#print axioms multiplier_ae
end WinterHilbert
end
end

/- Source file Formal/Lean/WinterDriftOperator.lean -/
section
open Set Filter Topology MeasureTheory WinterBridge WinterStar
open scoped RealInnerProductSpace
noncomputable section
namespace WinterHilbert.Cube
set_option maxHeartbeats 1550000
variable {V E W : Type} [Fintype V] [Nonempty V] [Fintype E]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    (D : Cube V E W)

/-- Even when ij is not listed in this orientation, recover the oriented
gradient difference in the ordinary L² space. Return zero on the diagonal. -/
def read (i j : V) : D.H W →L[ℝ] D.Z W :=
  (read_exists (D.L W) D.pairs i j).choose.comp (space D.e D.f (D.L W)).subtypeL

omit [Fintype E] in
theorem read_pack (i j : V) (x : V → D.Z W) :
    D.read i j (D.pack W x) = x i - x j :=
  (read_exists (D.L W) D.pairs i j).choose_spec x

variable {β : V → V → W → (W →L[ℝ] ℝ)} (hc : ∀ i j, Continuous (β i j))

def row (i : V) : D.H W →L[ℝ] D.Z ℝ :=
  ∑ j, (multiplier D.t (hc i j)).comp (D.read i j)

/-- Projected drift on the weighted difference spaces. For the physical
drift the coefficient βij already includes the j-th Gibbs probability. -/
def B : D.H W →L[ℝ] D.H ℝ := (D.pack ℝ).comp (ContinuousLinearMap.pi (D.row hc))

omit [Fintype E] in
theorem row_pack (i : V) (x : V → D.Z W) :
    D.row hc i (D.pack W x) = ∑ j, multiplier D.t (hc i j) (x i - x j) := by
  simp only [row,sum_apply,ContinuousLinearMap.comp_apply,read_pack]

omit [Fintype E] in
theorem row_ae (i : V) (x : V → D.Z W) :
    D.row hc i (D.pack W x) =ᵐ[flat W D.t] fun z => ∑ j, β i j z (x i z - x j z) := by
  rw [row_pack]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have step (j : V) : multiplier D.t (hc i j) (x i-x j) =ᵐ[flat W D.t]
      fun z => β i j z (x i z - x j z) := by
    refine (multiplier_ae _ _ _).trans ?_
    filter_upwards [Lp.coeFn_sub (x i) (x j)] with z hz
    rw [hz];rfl
  filter_upwards [ae_all_iff.mpr step] with z hz
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => hz j

include hc in
omit [Nonempty V] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem row_cont {U : V → W → W} (h : ∀ i, Continuous (U i)) (i : V) :
    Continuous (fun z => ∑ j, β i j z (U i z - U j z)) := by
  exact continuous_finsetSum _ fun j _ => (hc i j).clm_apply ((h i).sub (h j))

omit [Fintype E] in
theorem B_fields {U : V → W → W} (h : ∀ i, Continuous (U i)) :
    D.B hc (D.fields h) = D.fields (U:=fun i z => ∑ j, β i j z (U i z - U j z))
      (row_cont hc h) := by
  change D.pack ℝ (fun i => D.row hc i (D.pack W (D.take h))) = D.pack ℝ _
  apply congrArg (D.pack ℝ)
  funext i
  apply Lp.ext
  refine (D.row_ae hc i (D.take h)).trans (EventuallyEq.trans ?_
    (D.mem (row_cont hc h i)).coeFn_toLp.symm)
  have he (j : V) : D.take h j =ᵐ[flat W D.t] U j := (D.mem (h j)).coeFn_toLp
  filter_upwards [ae_all_iff.mpr he] with z hz
  exact Finset.sum_congr rfl fun j _ => by rw [hz,hz]

#print axioms B
#print axioms row_ae
#print axioms B_fields
end WinterHilbert.Cube
end
end

/- Source file Formal/Lean/WinterHessian.lean -/
section

/-!
Derivatives of the physical Gibbs weights. The drift is a continuous
linear functional. Its derivative evaluated on a fixed vector yields
the covariance form, with no regularity or moment hypothesis.
-/
open WinterWedge
open scoped RealInnerProductSpace
noncomputable section
namespace WinterCurtain
set_option maxHeartbeats 850000
variable {V W : Type} [Fintype V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  (r : V → W) (b : V → ℝ) (n : ℕ)

def q (i : V) := rate n • (innerSL ℝ (r i))

def bary (x : W) := ∑ k, p r b n x k • q r n k

def relativeQ (x : W) (i : V) := q r n i - bary r b n x

def logZ (x : W) := Real.log (∑ k, Real.exp (logit r b n x k))

def potential (i j : V) (x : W) :=
  (1/2 : ℝ) * ‖x‖^2 - Real.log (p r b n x i) - Real.log (p r b n x j)

def drift (i j : V) (x : W) := innerSL ℝ x - relativeQ r b n x i - relativeQ r b n x j

def cov (x u v : W) : ℝ :=
  ∑ k, p r b n x k * (relativeQ r b n x k u * relativeQ r b n x k v)

omit [Fintype V] in
lemma d_logit (x : W) (i : V) :
    HasFDerivAt (fun y => logit r b n y i) (q r n i) x :=
  ((innerSL ℝ (r i)).hasFDerivAt.add_const (b i)).const_mul (rate n)

variable [Nonempty V]

lemma d_logZ (x : W) : HasFDerivAt (logZ r b n) (bary r b n x) x := by
  let z := ∑ k, Real.exp (logit r b n x k)
  have hz : z ≠ 0 := (partition_pos r b n x).ne'
  have ht := HasFDerivAt.fun_sum (u:=Finset.univ)
    (A:=fun k y => Real.exp (logit r b n y k))
    (A':=fun k => Real.exp (logit r b n x k) • q r n k)
    (fun k _ => (d_logit r b n x k).exp)
  convert ht.log hz using 1 <;> try rfl
  unfold bary
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_smul,mul_comm]
  simp [p,div_eq_mul_inv]

theorem d_logp (x : W) (i : V) :
    HasFDerivAt (fun y => Real.log (p r b n y i)) (relativeQ r b n x i) x := by
  have eq : (fun y => Real.log (p r b n y i)) = fun y => logit r b n y i - logZ r b n y := by
    funext y
    rw [p,Real.log_div (Real.exp_pos _).ne' (partition_pos r b n y).ne',Real.log_exp]
    rfl
  rw [eq]
  exact (d_logit r b n x i).fun_sub (d_logZ r b n x)

theorem d_p (x : W) (i : V) :
    HasFDerivAt (fun y => p r b n y i)
      (p r b n x i • relativeQ r b n x i) x := by
  simpa only [Real.exp_log (p_pos r b n _ i)] using (d_logp r b n x i).exp

theorem exp_potential (i j : V) (x : W) :
    Real.exp (-potential r b n i j x) =
      Real.exp (-(‖x‖^2)/2) * (p r b n x i * p r b n x j) := by
  rw [potential,show -((1/2 : ℝ) * ‖x‖^2 - Real.log (p r b n x i) - Real.log (p r b n x j))
      = -(‖x‖^2)/2 + (Real.log (p r b n x i) + Real.log (p r b n x j)) by ring,
    Real.exp_add,Real.exp_add,Real.exp_log (p_pos _ _ _ _ _),Real.exp_log (p_pos _ _ _ _ _)]

theorem d_potential (i j : V) (x : W) :
    HasFDerivAt (potential r b n i j) (drift r b n i j x) x := by
  have h : HasFDerivAt (fun y : W => (1/2:ℝ) * ‖y‖^2) (innerSL ℝ x) x := by
    convert (hasFDerivAt_id (𝕜:=ℝ) x).norm_sq.const_mul (1/2 : ℝ) using 1 <;> try rfl
    ext y
    simp
  exact (h.fun_sub (d_logp r b n x i)).fun_sub (d_logp r b n x j)

theorem d_weight (i j : V) (x : W) :
    HasFDerivAt (fun y => Real.exp (-potential r b n i j y))
      (Real.exp (-potential r b n i j x) • (-drift r b n i j x)) x :=
  (d_potential r b n i j x).neg.exp
#print axioms d_logp
#print axioms d_p
#print axioms exp_potential
#print axioms d_potential
#print axioms d_weight

theorem relative_sum (x v : W) :
    (∑ k, p r b n x k * relativeQ r b n x k v) = 0 := by
  simp only [relativeQ,sub_apply,mul_sub,Finset.sum_sub_distrib,
    ← Finset.sum_mul,sum_p,one_mul,bary,sum_apply,
    smul_apply,smul_eq_mul,sub_self]

theorem d_bary (x u v : W) :
    fderiv ℝ (fun y => bary r b n y u) x v = cov r b n x u v := by
  have ht := HasFDerivAt.fun_sum (u:=Finset.univ)
    (A:=fun k y => p r b n y k * q r n k u)
    (A':=fun k => q r n k u • (p r b n x k • relativeQ r b n x k))
    (fun k _ => (d_p r b n x k).mul_const (q r n k u))
  have eq : (fun y => bary r b n y u) = (fun y => ∑ k, p r b n y k * q r n k u) := by
    simp only [bary,sum_apply,smul_apply,smul_eq_mul]
  rw [eq,ht.fderiv,sum_apply,cov]
  conv_rhs => rw [← add_zero (∑ k, _), ← mul_zero (bary r b n x u),
    ← relative_sum r b n x v,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [relativeQ,sub_apply,smul_apply,smul_eq_mul]
  ring
#print axioms relative_sum
#print axioms d_bary

theorem bary_smooth (u : W) :
    ContDiff ℝ ⊤ (fun y => bary r b n y u) := by
  simp only [bary,sum_apply,smul_apply,smul_eq_mul]
  apply ContDiff.sum
  intro i _
  exact (p_smooth r b n i).mul contDiff_const

/-- Frechet derivative of the first derivative evaluated on a fixed vector. -/
theorem hessian (i j : V) (x u v : W) :
    fderiv ℝ (fun y => fderiv ℝ (potential r b n i j) y u) x v =
      ⟪u,v⟫ + 2 * cov r b n x u v := by
  have E : (fun y => fderiv ℝ (potential r b n i j) y u) =
      fun y => innerSL ℝ u y + 2 * bary r b n y u - (q r n i u + q r n j u) := by
    funext y
    rw [(d_potential r b n i j y).fderiv]
    simp only [drift,relativeQ,sub_apply,innerSL_apply_apply,real_inner_comm y u]
    ring
  have hb := ((bary_smooth r b n u).differentiable (by simp) x).hasFDerivAt
  have hd := ((innerSL ℝ u).hasFDerivAt.fun_add (hb.const_mul 2)).sub_const
    (q r n i u + q r n j u)
  rw [E,hd.fderiv,add_apply,smul_apply,smul_eq_mul,innerSL_apply_apply,d_bary]

theorem hessian_ge (i j : V) (x u : W) :
    ‖u‖^2 ≤ fderiv ℝ (fun y => fderiv ℝ (potential r b n i j) y u) x u := by
  rw [hessian,real_inner_self_eq_norm_sq]
  apply le_add_of_nonneg_right
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ =>
    mul_nonneg (p_pos r b n x k).le (mul_self_nonneg _))
#print axioms hessian
#print axioms hessian_ge
end WinterCurtain
end
end

/- Source file Formal/Lean/WinterPairCurvature.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner WinterVariation Winter.Fibres
open scoped RealInnerProductSpace
noncomputable section
namespace WinterPair
set_option maxHeartbeats 850000
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

open WinterTriangle WinterVolume
variable {p : V → ℝ}

omit [Nonempty V] [DecidableEq V] in
theorem dispersion (hp : ∑ i, p i = 1) (u : V → ℝ) (hz : ∑ i, p i * u i = 0) :
    (∑ i, ∑ j, p i * p j * (u i-u j)^2) = 2 * ∑ i, p i * (u i)^2 := by
  have E (i j) : p i*p j*(u i-u j)^2 =
      p j*(p i*u i^2) + p i*(p j*u j^2) - 2*(p i*u i)*(p j*u j) := by ring
  have e (i) : (∑ j, p i*p j*(u i-u j)^2) =
      p i*u i^2 + p i*(∑ j, p j*u j^2) := by
    simp only [E,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ← Finset.sum_mul,← Finset.mul_sum,hp,hz,mul_zero,sub_zero,one_mul]
  simp only [e,Finset.sum_add_distrib, ← Finset.sum_mul,hp,one_mul,two_mul]

/-- Covariance contribution to the Bochner identity for each difference. -/
def variance (p : V → ℝ) (Y : V → V → ℝ) (i j : V) :=
  ∑ k, p k * ((Y i k - Y j k) - (mean p Y i - mean p Y j))^2

omit [Nonempty V] [DecidableEq V] in
theorem curvature_variance (hp : ∑ i, p i = 1) (hn : ∀ i, 0 ≤ p i)
    (Y : V → V → ℝ) :
    curv p Y = ∑ i, ∑ j, p i * p j * variance p Y i j := by
  let C := cent p Y
  have z (k) : ∑ i, p i * C i k = 0 := by
    simp only [C,cent,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.sum_mul,hp,one_mul]
    ring
  have e (i j) : p i * p j * variance p Y i j =
      ∑ k, p k * (p i * p j * (C i k - C j k)^2) := by
    rw [variance,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have eq : C i k - C j k = (Y i k-Y j k) - (mean p Y i-mean p Y j) := by
      unfold C cent
      ring
    rw [eq]
    ring
  have reindex (i) :
      (∑ j, p i * p j * variance p Y i j) =
       ∑ k, ∑ j, p k * (p i * p j * (C i k - C j k)^2) := by
    simp_rw [e]
    rw [Finset.sum_comm]
  simp_rw [reindex]
  rw [Finset.sum_comm (f:=fun i k => ∑ j, p k * (p i * p j * (C i k - C j k)^2))]
  simp only [curv,Matrix.trace,Matrix.diag_apply, Matrix.mul_apply,Matrix.transpose_apply,
    scaled,← Finset.mul_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [dispersion hp (fun i => C i k) (z k),Finset.mul_sum, mul_left_comm (p k)]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have s := Real.sq_sqrt (mul_nonneg (hn i) (hn k))
  unfold C
  linear_combination 2 * (cent p Y i k)^2 * s

#print axioms curvature_variance

end WinterPair
end
end

/- Source file Formal/Lean/WinterHessianCurvature.lean -/
section

/-!
Identification of the algebraic curvature term with the Hessian of
the actual Gibbs potential and of the algebraic step with the pair
operator. The factor 1/2 accounts for the two orientations of a pair.
-/
open WinterWedge WinterTriangle WinterVolume
open scoped RealInnerProductSpace
noncomputable section
namespace WinterCurtain
set_option maxHeartbeats 850000
variable {V W : Type} [Fintype V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  (r : V → W) (b : V → ℝ) (n : ℕ)

def table (u : V → W) (i j : V) := q r n j (u i)

def common (x : W) (u : V → W) (l : V → ℝ) (i : V) :=
  l i + ⟪x,u i⟫ + 2 * bary r b n x (u i)

/-- l i is the negative Laplacian and u i the gradient of the i-th test. -/
def operator (x : W) (u : V → W) (l : V → ℝ) (i j : V) :=
  l i - l j + fderiv ℝ (potential r b n i j) x (u i - u j)

def residual (x : W) (u : V → W) (i j : V) :=
  fderiv ℝ (fun y => fderiv ℝ (potential r b n i j) y (u i-u j)) x (u i-u j) -
    ‖u i-u j‖^2

lemma variance_eq (x : W) (u : V → W) (i j : V) :
    cov r b n x (u i-u j) (u i-u j) =
      WinterPair.variance (p r b n x) (table r n u) i j := by
  unfold cov WinterPair.variance
  apply Finset.sum_congr rfl
  intro k _
  simp only [relativeQ,sub_apply,map_sub,← pow_two,bary,sum_apply,smul_apply,smul_eq_mul,
    table,WinterTriangle.mean]
  ring

variable [Nonempty V]

theorem operator_eq (x : W) (u : V → W) (l : V → ℝ) :
    operator r b n x u l = step (common r b n x u l) (table r n u) := by
  funext i j
  rw [operator,(d_potential r b n i j x).fderiv]
  simp only [step,common,table,drift,relativeQ,sub_apply,map_sub,innerSL_apply_apply]
  ring

theorem residual_eq (x : W) (u : V → W) (i j : V) :
    residual r b n x u i j =
      2 * WinterPair.variance (p r b n x) (table r n u) i j := by
  rw [residual,hessian,real_inner_self_eq_norm_sq,variance_eq]
  ring

theorem curvature_eq (x : W) (u : V → W) :
    (∑ i, ∑ j, p r b n x i * p r b n x j * residual r b n x u i j) / 2 =
      curv (p r b n x) (table r n u) := by
  rw [WinterPair.curvature_variance (sum_p r b n x) (fun i => (p_pos r b n x i).le),
    div_eq_iff (by norm_num : (2:ℝ) ≠ 0),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [residual_eq]
  ring

/-- The extra physical curvature pays for the entire loss of projection.
No boundary integration or Green identity is used at this point. -/
theorem pointwise_loss (x : W) (u : V → W) (l : V → ℝ) :
    normSq (p r b n x) (operator r b n x u l) ≤
      (∑ i, ∑ j, p r b n x i * p r b n x j * residual r b n x u i j) / 2 +
      normSq (p r b n x) (proj (p r b n x) (operator r b n x u l)) := by
  rw [operator_eq,curvature_eq]
  exact loss_bound (sum_p r b n x) (fun i => (p_pos r b n x i).le) _ _
#print axioms variance_eq
#print axioms operator_eq
#print axioms residual_eq
#print axioms curvature_eq
#print axioms pointwise_loss
end WinterCurtain
end
end

/- Source file Formal/Lean/WinterPairMeasure.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterBridge WinterWedge WinterCurtain
  WinterTriangle WinterVolume WinterHilbert
open scoped RealInnerProductSpace
noncomputable section
namespace WinterIntegral
set_option maxHeartbeats 1500000
variable {V W : Type} [Fintype V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable (r : V → W) (b : V → ℝ) (n t : ℕ)

def ambient (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] (n t : ℕ) :=
  ENNReal.ofReal (rate n) • ((stdGaussian W).restrict (box W t))

theorem common_integral (i j : V) (F : W → ℝ) :
    (∫ x in box W t, F x ∂ν r b i j n) = ∫ x,
      p r b n x i * p r b n x j * F x ∂ambient W n t := by
  have m : Measurable (fun x => ENNReal.ofReal (rate n * (p r b n x i * p r b n x j))) :=
    (continuous_const.mul ((p_smooth _ _ _ _).continuous.mul
      (p_smooth _ _ _ _).continuous)).measurable.ennreal_ofReal
  rw [ν,restrict_withDensity (show MeasurableSet (box W t) from (cubeExhaust W).meas t),integral_withDensity_eq_integral_toReal_smul m
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _, ambient,integral_smul_measure,
    ENNReal.toReal_ofReal (WinterLayer.hrate n).le,smul_eq_mul,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (mul_nonneg (WinterLayer.hrate n).le
    (mul_nonneg (p_pos _ _ _ _ _).le (p_pos _ _ _ _ _).le)),smul_eq_mul,mul_assoc]

def coeff (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (n : ℕ) :=
  (Real.sqrt (2*Real.pi))⁻¹ ^ Module.finrank ℝ W * rate n

theorem volume_integral (i j : V) (F : W → ℝ) :
    (∫ x in box W t, F x ∂ν r b i j n) =
      coeff W n * ∫ x in box W t, F x * Real.exp (-potential r b n i j x) := by
  rw [nu_law,restrict_withDensity (show MeasurableSet (box W t) from (cubeExhaust W).meas t),
    integral_withDensity_eq_integral_toReal_smul (density_cont r b i j n).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),←integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (density_pos r b i j n x).le,smul_eq_mul,exp_potential]
  unfold density gauss coeff
  ring

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem smooth (i j : V) : ContDiff ℝ 2 (potential r b n i j) :=
  ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub
    (((p_smooth r b n i).of_le (by simp)).log fun x => (p_pos _ _ _ x i).ne')).sub
    (((p_smooth r b n j).of_le (by simp)).log fun x => (p_pos _ _ _ x j).ne')

theorem int {F : W → ℝ} (h : Continuous F) :
    Integrable F (ambient W n t) :=
  (h.continuousOn.integrableOn_compact (box_compact t) (μ:=stdGaussian W)).smul_measure
    ENNReal.ofReal_ne_top

#print axioms common_integral
#print axioms volume_integral
#print axioms smooth
#print axioms int
end WinterIntegral
end
end

/- Source file Formal/Lean/WinterDir.lean -/
section
open MeasureTheory Set Filter Topology WinterBridge
open scoped RealInnerProductSpace
noncomputable section
namespace WinterGreen
set_option maxHeartbeats 850000
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

def d (k : Fin (Module.finrank ℝ W)) (f : W → ℝ) (x : W) :=
  fderiv ℝ f x (stdOrthonormalBasis ℝ W k)

omit [MeasurableSpace W] [BorelSpace W] in
theorem d_cont (k : Fin (Module.finrank ℝ W)) {f : W → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (d k f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

#print axioms d
#print axioms d_cont

end WinterGreen
end
end

/- Source file Formal/Lean/WinterNeumannBoundary.lean -/
section

/-!
Derivatives and Neumann boundary data in the standard orthonormal
basis. The boundary condition is imposed on the entire supporting
hyperplane. This is automatic for the cosine polynomials used here.
-/
open MeasureTheory WinterBridge WinterGreen
open scoped RealInnerProductSpace
noncomputable section
namespace WinterBochner
set_option maxHeartbeats 850000
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {u v : W → ℝ}
local notation "I" => Fin (Module.finrank ℝ W)

def Wall (t : ℕ) (u : W → ℝ) : Prop :=
  ∀ (k : I) (x : W), |⟪stdOrthonormalBasis ℝ W k,x⟫| = (t:ℝ)+1 → d k u x = 0

def grad (u : W → ℝ) (x : W) := (InnerProductSpace.toDual ℝ W).symm (fderiv ℝ u x)

def negLap (u : W → ℝ) (x : W) := ∑ k, -(d k (d k u) x)

def hessSq (u : W → ℝ) (x : W) := ∑ k, ∑ j, (d j (d k u) x)^2

lemma hessSq_nonneg (u : W → ℝ) (x : W) : 0 ≤ hessSq u x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma grad_cont (hu : ContDiff ℝ 1 u) : Continuous (grad u) :=
  (InnerProductSpace.toDual ℝ W).symm.continuous.comp (hu.continuous_fderiv one_ne_zero)

lemma d_C1 (k : I) (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (d k u) :=
  (hu.fderiv_right (by norm_num : (1:WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const

lemma d_C2 (k : I) (hu : ContDiff ℝ 3 u) : ContDiff ℝ 2 (d k u) :=
  (hu.fderiv_right (by norm_num : (2:WithTop ℕ∞) + 1 ≤ 3)).clm_apply contDiff_const

lemma negLap_cont (hu : ContDiff ℝ 2 u) : Continuous (negLap u) :=
  continuous_finsetSum _ fun i _ => (d_cont i (d_C1 i hu)).neg

lemma hessSq_cont (hu : ContDiff ℝ 2 u) : Continuous (hessSq u) :=
  continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun j _ =>
    (d_cont j (d_C1 k hu)).pow 2

lemma grad_inner (u : W → ℝ) (x v : W) :
    ⟪grad u x,v⟫ = fderiv ℝ u x v := InnerProductSpace.toDual_symm_apply

lemma grad_norm (u : W → ℝ) (x : W) :
    ‖grad u x‖ = ‖fderiv ℝ u x‖ := (InnerProductSpace.toDual ℝ W).symm.norm_map _

lemma grad_basis (u : W → ℝ) (x : W) :
    ∑ k, d k u x • stdOrthonormalBasis ℝ W k = grad u x := by
  have E := (stdOrthonormalBasis ℝ W).sum_repr (grad u x)
  simp only [OrthonormalBasis.repr_apply_apply,real_inner_comm (grad u x),grad_inner] at E
  exact E

lemma grad_apply (u : W → ℝ) (x : W) (L : W →L[ℝ] ℝ) :
    L (grad u x) = ∑ k, d k u x * L (stdOrthonormalBasis ℝ W k) := by
  rw [← grad_basis,map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _

lemma grad_sub (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (x : W) :
    grad (fun y => u y - v y) x = grad u x - grad v x := by
  unfold grad
  rw [((hu.differentiable one_ne_zero x).hasFDerivAt.fun_sub
    (hv.differentiable one_ne_zero x).hasFDerivAt).fderiv,map_sub]

lemma d_sub (k : I) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    d k (fun y => u y - v y) = fun y => d k u y - d k v y := by
  funext x
  unfold d
  rw [((hu.differentiable one_ne_zero x).hasFDerivAt.fun_sub
    (hv.differentiable one_ne_zero x).hasFDerivAt).fderiv,sub_apply]

lemma negLap_sub (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : W) :
    negLap (fun y => u y - v y) x = negLap u x - negLap v x := by
  rw [negLap,negLap,negLap,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [d_sub i (hu.of_le (by norm_num)) (hv.of_le (by norm_num)),
    d_sub i (d_C1 i hu) (d_C1 i hv)]
  ring

lemma Wall.sub {t : ℕ} (a : Wall t u) (b : Wall t v)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    Wall t (fun y => u y - v y) := by
  intro i x hx
  simp only [d_sub i hu hv, a i x hx,b i x hx,sub_self]

lemma Wall.tangent {t : ℕ} (a : Wall t u) (hu : ContDiff ℝ 2 u)
    {i j : I} (ij : i ≠ j) (x : W) (hx : |⟪stdOrthonormalBasis ℝ W i,x⟫| = (t:ℝ)+1) :
    d j (d i u) x = 0 := by
  let e := stdOrthonormalBasis ℝ W
  let F := fun s : ℝ => x + s • e j
  have hF : HasDerivAt F (e j) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (e j)).const_add x)
  have he : F 0 = x := by simp [F]
  have z : d i u ∘ F = fun _ => 0 := by
    funext s
    apply a
    change |⟪e i,x+s • e j⟫| = _
    rw [inner_add_right,real_inner_smul_right,e.orthonormal.inner_eq_zero ij,mul_zero,add_zero]
    exact hx
  have h := ((d_C1 i hu).differentiable one_ne_zero (F 0)).hasFDerivAt.comp_hasDerivAt 0 hF
  rw [z,he] at h
  exact h.unique (hasDerivAt_const _ _)

#print axioms grad_norm
#print axioms grad_basis
#print axioms negLap_sub
#print axioms hessSq_nonneg
#print axioms hessSq_cont
#print axioms Wall.tangent
end WinterBochner
end
end

/- Source file Formal/Lean/WinterPairSum.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterBridge WinterWedge WinterCurtain
  WinterTriangle WinterVolume WinterHilbert
open scoped RealInnerProductSpace
noncomputable section
namespace WinterIntegral
open WinterBochner
set_option maxHeartbeats 1500000
variable {V W : Type} [Fintype V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable (r : V → W) (b : V → ℝ) (n t : ℕ)

def avg (F : V → V → W → ℝ) :=
  (∑ i, ∑ j, ∫ x in box W t, F i j x ∂ν r b i j n)/2

def meanAt (F : V → V → W → ℝ) (x : W) :=
  (∑ i, ∑ j, p r b n x i * p r b n x j * F i j x)/2

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem ct_weight (F : V → V → W → ℝ) (hc : ∀ i j, Continuous (F i j)) (i j : V) :
    Continuous (fun x => p r b n x i * p r b n x j * F i j x) :=
  ((p_smooth _ _ _ _).continuous.mul (p_smooth _ _ _ _).continuous).mul (hc i j)

theorem int_mean (F : V → V → W → ℝ) (hc : ∀ i j, Continuous (F i j)) :
    Integrable (meanAt r b n F) (ambient W n t) :=
  int n t ((continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => ct_weight r b n F hc i j).div_const _)

theorem sum_mean (F : V → V → W → ℝ) (hc : ∀ i j, Continuous (F i j)) :
    avg r b n t F = ∫ x, meanAt r b n F x ∂ambient W n t := by
  have int1 (i) (j) := int n t (ct_weight r b n F hc i j)
  unfold avg meanAt
  rw [integral_div,integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ (fun j _ => int1 i j)]
  simp_rw [common_integral]
  refine congrArg (· / 2) (Finset.sum_congr rfl fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ => int1 i j)]

def velocities (g : V → W → ℝ) (x : W) (i : V) := grad (g i) x
def laps (g : V → W → ℝ) (x : W) (i : V) := negLap (g i) x
def pairG (g : V → W → ℝ) (i j : V) (x : W) :=
  ‖velocities g x i - velocities g x j‖^2
def pairH (g : V → W → ℝ) (i j : V) := hessSq (fun x => g i x - g j x)
def pairR (g : V → W → ℝ) (i j : V) (x : W) :=
  residual r b n x (velocities g x) i j
def pairT (g : V → W → ℝ) (i j : V) (x : W) :=
  operator r b n x (velocities g x) (laps g x) i j ^ 2
def rowT (g : V → W → ℝ) (x : W) :=
  mean (p r b n x) (operator r b n x (velocities g x) (laps g x))
def pairP (g : V → W → ℝ) (i j : V) (x : W) :=
  (rowT r b n g x i - rowT r b n g x j)^2

#print axioms int_mean
#print axioms sum_mean
end WinterIntegral
end
end
