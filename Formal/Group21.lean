module
/- Daniel Kanaan, Winter Lean supplement 1.0.0. Lean module port.
   Files grouped in sections. Imports and visibility adapted for Lean 4.36.0. -/
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Formal.Group20
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Formal.Group19
public import Formal.Group18
public import Formal.Group17
public import Formal.Group10

@[expose] public section

/- Source file Formal/Lean/WinterCosines.lean -/
section

/-!
Uniform density of ordinary product cosines, including the zero frequency.
On a closed cube θ is the affine rescaling of each coordinate to [0,π].
-/
open ContinuousMap
noncomputable section
namespace WinterVolume.Cosines
variable {A X : Type} [TopologicalSpace X] (θ : A → C(X,ℝ))

def generator (i : A) : C(X,ℝ) :=
  ⟨fun x => Real.cos (θ i x), Real.continuous_cos.comp (θ i).continuous⟩

variable [Fintype A]
def mode (k : A → ℕ) : C(X,ℝ) :=
  ⟨fun x => ∏ i, Real.cos (k i * θ i x),
    continuous_finsetProd _ (fun i _ =>
      Real.continuous_cos.comp (continuous_const.mul (θ i).continuous))⟩

def space := Submodule.span ℝ (Set.range (mode θ))

theorem belongs (k : A → ℕ) : mode θ k ∈ space θ :=
  Submodule.subset_span (Set.mem_range_self k)

theorem one : 1 ∈ space θ := by
  have eq : mode θ 0 = 1 := by ext x; simp [mode]
  rw [← eq]
  exact belongs θ 0

set_option maxHeartbeats 690000 in
theorem recurrence (k : A → ℕ) (j : A) : generator θ j * mode θ k ∈ space θ := by
  classical
  let update := fun n => Function.update k j n
  let P := fun x => ∏ i ∈ Finset.univ.erase j, Real.cos (k i * θ i x)
  have byCoord (x : X) (n : ℕ) :
      mode θ (update n) x = Real.cos (n * θ j x) * P x := by
    change (∏ i, Real.cos (Function.update k j n i * θ i x)) = _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),Function.update_self]
    apply congrArg (fun r : ℝ => Real.cos (n * θ j x) * r)
    refine Finset.prod_congr rfl ?_
    intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  let d := if k j = 0 then 1 else k j - 1
  have eq : generator θ j * mode θ k =
      (1/2:ℝ) • (mode θ (update (k j + 1)) + mode θ (update d)) := by
    ext x
    rw [ContinuousMap.mul_apply,ContinuousMap.smul_apply,ContinuousMap.add_apply,byCoord,byCoord]
    have e : mode θ k x = Real.cos (k j * θ j x) * P x := by
      simpa [update] using byCoord x (k j)
    have diff : Real.cos (d * θ j x) = Real.cos (k j * θ j x - θ j x) := by
      by_cases h : k j = 0
      · simp [d,h]
      · simp only [d, ite_eq_right h,Nat.cast_sub (show 1 ≤ k j by omega),Nat.cast_one,sub_mul,one_mul]
    rw [e,diff,Real.cos_sub, Nat.cast_add,Nat.cast_one,add_mul,one_mul,Real.cos_add]
    change Real.cos (θ j x) * _ = (1/2:ℝ) * _
    ring
  rw [eq]
  exact (space θ).smul_mem _ ((space θ).add_mem (belongs θ _) (belongs θ _))
#print axioms recurrence

theorem invariant (j : A) (f : C(X,ℝ)) (hf : f ∈ space θ) :
    generator θ j * f ∈ space θ := by
  induction hf using Submodule.span_induction with
  | mem g h =>
    obtain ⟨k,rfl⟩ := h
    exact recurrence θ k j
  | zero => simp
  | add g h _ _ hg hh => rw [mul_add]; exact (space θ).add_mem hg hh
  | smul a g _ hg => rw [mul_smul_comm]; exact (space θ).smul_mem _ hg

theorem adjoin_le : (↑(Algebra.adjoin ℝ (Set.range (generator θ))) : Set C(X,ℝ))
    ⊆ (space θ : Set C(X,ℝ)) := by
  intro f hf
  have a : ∀ g ∈ space θ, f * g ∈ space θ := by
    change f ∈ Algebra.adjoin ℝ (Set.range (generator θ)) at hf
    induction hf using Algebra.adjoin_induction with
    | mem g h =>
      obtain ⟨i,rfl⟩ := h
      exact invariant θ i
    | algebraMap a =>
      intro g hg
      rw [← Algebra.smul_def]
      exact (space θ).smul_mem _ hg
    | add f g _ _ hf hg =>
      intro u hu
      rw [add_mul]
      exact (space θ).add_mem (hf u hu) (hg u hu)
    | mul f g _ _ hf hg =>
      intro u hu
      rw [mul_assoc]
      exact hf _ (hg u hu)
  simpa using a 1 (one θ)
#print axioms adjoin_le

theorem dense [CompactSpace X]
    (range : ∀ i x, θ i x ∈ Set.Icc 0 Real.pi)
    (sep : ∀ x y, (∀ i, θ i x = θ i y) → x = y) :
    Dense (space θ : Set C(X,ℝ)) := by
  let S := Algebra.adjoin ℝ (Set.range (generator θ))
  have hs : S.SeparatesPoints := by
    intro x y h
    have d : ¬∀ i, θ i x = θ i y := fun eq => h (sep _ _ eq)
    obtain ⟨i,hi⟩ := not_forall.mp d
    refine ⟨generator θ i,⟨generator θ i,Algebra.subset_adjoin (Set.mem_range_self i),rfl⟩,?_⟩
    exact fun e => hi (Real.injOn_cos (range i x) (range i y) e)
  refine Dense.mono (adjoin_le θ) ?_
  intro f
  exact continuousMap_mem_subalgebra_closure_of_separatesPoints S hs f
#print axioms dense
end WinterVolume.Cosines
end
end

/- Source file Formal/Lean/WinterBoxAngle.lean -/
section
open MeasureTheory Set Filter Topology WinterBridge
open scoped RealInnerProductSpace
noncomputable section
namespace WinterModes
open WinterBochner WinterGreen

set_option maxHeartbeats 850000
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

open WinterVolume
variable (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  (t : ℕ)

def θ (k : Fin (Module.finrank ℝ W)) : C(↥(box W t),ℝ) :=
  ⟨fun x => angle t ⟪stdOrthonormalBasis ℝ W k,(x:W)⟫, by unfold angle; fun_prop⟩

theorem θ_range (k : Fin (Module.finrank ℝ W)) (x : box W t) :
    θ W t k x ∈ Icc 0 Real.pi := by
  let v := ⟪stdOrthonormalBasis ℝ W k,(x:W)⟫
  have h : |v| ≤ radius t := x.property k
  obtain ⟨l,u⟩ := abs_le.mp h
  change 0 ≤ factor t * (v + radius t) ∧ factor t * (v + radius t) ≤ Real.pi
  refine ⟨mul_nonneg (factor_pos t).le (by linarith),?_⟩
  exact (mul_le_mul_of_nonneg_left (add_le_add_left u _) (factor_pos t).le).trans_eq
    (angle_top t)

theorem θ_sep (x y : box W t) (h : ∀ i, θ W t i x = θ W t i y) : x = y := by
  apply Subtype.ext
  have read (k : Fin (Module.finrank ℝ W)) :
      ⟪stdOrthonormalBasis ℝ W k,(x:W)⟫ = ⟪stdOrthonormalBasis ℝ W k,(y:W)⟫ :=
    add_right_cancel (mul_left_cancel₀ (factor_pos t).ne' (h k))
  rw [← (stdOrthonormalBasis ℝ W).sum_repr' (x:W),
    ← (stdOrthonormalBasis ℝ W).sum_repr' (y:W)]
  simp_rw [read]

instance box_space : CompactSpace (box W t) :=
  isCompact_iff_compactSpace.mp (compact W t)

theorem θ_dense : Dense (Cosines.space (θ W t) : Set C(↥(box W t),ℝ)) :=
  Cosines.dense _ (θ_range W t) (θ_sep W t)

#print axioms θ_dense

end WinterModes
end
end

/- Source file Formal/Lean/WinterBoxPull.lean -/
section
open MeasureTheory Set Filter Topology WinterBridge
open scoped RealInnerProductSpace
noncomputable section
namespace WinterModes
open WinterBochner WinterGreen

set_option maxHeartbeats 850000
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

open WinterHilbert
open scoped ENNReal
variable (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] (t : ℕ)

def projectBox (x : W) : box W t := by
  classical
  exact if hx : x ∈ box W t then ⟨x,hx⟩ else
    ⟨0,fun _ => by rw [inner_zero_right,abs_zero]; positivity⟩

theorem project_meas : Measurable (projectBox W t) := by
  classical
  exact Measurable.dite measurable_id measurable_const ((cubeExhaust W).meas t)

theorem project_ae :
    (fun x => (projectBox W t x : W)) =ᵐ[flat W t] id := by
  filter_upwards [show ∀ᵐ x ∂flat W t, x ∈ box W t from
    ae_restrict_mem ((cubeExhaust W).meas t)] with x hx
  simp [projectBox,hx]

def cubeLaw : Measure (box W t) := (flat W t).map (projectBox W t)

instance cubeLaw_finite : IsFiniteMeasure (cubeLaw W t) :=
  Measure.isFiniteMeasure_map _ _

theorem project_preserving :
    MeasurePreserving (projectBox W t) (flat W t) (cubeLaw W t) :=
  ⟨project_meas W t,rfl⟩

/-- Turn continuous functions on the compact cube into L² classes on the
ambient space, using the restricted measure. -/
def incl : C(↥(box W t),ℝ) →L[ℝ] Lp ℝ 2 (flat W t) :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ (project_preserving W t)).toContinuousLinearMap.comp
    (ContinuousMap.toLp 2 (cubeLaw W t) ℝ)

theorem incl_ae (F : C(↥(box W t),ℝ)) :
    ⇑(incl W t F) =ᵐ[flat W t] (fun x => F (projectBox W t x)) := by
  have H := project_preserving W t
  exact (Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp 2 (cubeLaw W t) ℝ F) H).trans
    (H.quasiMeasurePreserving.ae_eq_comp
      (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) (cubeLaw W t) F))

theorem incl_dense : DenseRange (incl W t) := by
  have D := BoundedContinuousFunction.toLp_denseRange ℝ (flat W t) ℝ (by simp : (2:ℝ≥0∞) ≠ ∞)
  apply Dense.mono _ D
  rintro _ ⟨F,rfl⟩
  let G : C(↥(box W t),ℝ) := ⟨fun x => F x, F.continuous.comp continuous_subtype_val⟩
  refine ⟨G,Lp.ext ?_⟩
  apply (incl_ae W t G).trans
  apply EventuallyEq.trans _ (BoundedContinuousFunction.coeFn_toLp 2 (flat W t) ℝ F).symm
  filter_upwards [project_ae W t] with x hx
  exact congrArg F hx

#print axioms incl_dense
#print axioms incl_ae

end WinterModes
end
end

/- Source file Formal/Lean/WinterModeDensity.lean -/
section
open MeasureTheory Set Filter Topology WinterBridge
open scoped RealInnerProductSpace
noncomputable section
namespace WinterModes
open WinterBochner WinterGreen

set_option maxHeartbeats 850000
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

open WinterHilbert WinterVolume
variable (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] (t : ℕ)

theorem incl_mode (m : Fin (Module.finrank ℝ W) → ℕ) :
    incl W t (Cosines.mode (θ W t) m) = Real.sqrt (lengthSq t m) • lp W t m := by
  apply Lp.ext
  apply (incl_ae _ _ _).trans
  apply EventuallyEq.trans _ (Lp.coeFn_smul _ _).symm
  filter_upwards [project_ae W t,lp_ae (W:=W) t m] with x hx hm
  change mode t m (projectBox W t x : W) =
    Real.sqrt (lengthSq t m) * lp W t m x
  rw [hx,id_eq,hm,normal,← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (length_pos t m)).ne',one_mul]

theorem lp_dense :
    Dense (Submodule.span ℝ (Set.range (lp W t)) : Set (Lp ℝ 2 (flat W t))) := by
  let A := Submodule.span ℝ (Set.range (lp W t))
  have H (F : C(↥(box W t),ℝ)) (h : F ∈ Cosines.space (θ W t)) :
      incl W t F ∈ A := by
    induction h using Submodule.span_induction with
    | mem g h =>
      obtain ⟨k,rfl⟩ := h
      rw [incl_mode]
      exact A.smul_mem _ (Submodule.subset_span (mem_range_self k))
    | zero => rw [map_zero]; exact A.zero_mem
    | add f g _ _ hf hg => rw [map_add]; exact A.add_mem hf hg
    | smul a f _ hf => rw [map_smul]; exact A.smul_mem _ hf
  have K : Set.range (incl W t) ⊆ closure (A : Set (Lp ℝ 2 (flat W t))) := by
    rintro _ ⟨F,rfl⟩
    exact (incl W t).continuous.closure_preimage_subset _
      (closure_mono (show (Cosines.space (θ W t) : Set C(↥(box W t),ℝ)) ⊆
        incl W t ⁻¹' (A : Set (Lp ℝ 2 (flat W t))) from fun G h => H G h)
        (θ_dense W t F))
  intro F
  exact closure_minimal K isClosed_closure (incl_dense W t F)

#print axioms lp_dense
#print axioms incl_mode

end WinterModes
end
end

/- Source file Formal/Lean/WinterScalarBase.lean -/
section
open MeasureTheory Set Filter Topology WinterBridge WinterStar WinterVariation WinterModes
  WinterVolume WinterVolume.Frequencies
open scoped RealInnerProductSpace
noncomputable section
namespace WinterHilbert.Cube
set_option maxHeartbeats 1650000
variable {V E W : Type} [Fintype V] [Nonempty V] [Fintype E]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    (D : Cube V E W)

local notation "I" => Fin (Module.finrank ℝ W)
local notation "Idx" => Index (J V) (Fin (Module.finrank ℝ W))

def scalar (k : Idx) : D.H ℝ := D.tensor k.val.1 (lp W D.t k.val.2)

theorem scalar_orthonormal : Orthonormal ℝ (fun i => D.X ℝ (D.scalar i)) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [scalar,scalar,tensor_inner,orthonormal_iff_ite.mp (lp_orthonormal W D.t)]
  by_cases h : i = j
  · subst j; simp
  rw [ite_eq_right h]
  by_cases a : i.val.1 = j.val.1
  · have b : i.val.2 ≠ j.val.2 := fun e => h (Subtype.ext (Prod.ext a e))
    rw [ite_eq_right b,mul_zero]
  rw [ite_eq_right a,zero_mul]

#print axioms scalar_orthonormal

end WinterHilbert.Cube
end
end

/- Source file Formal/Lean/WinterScalar.lean -/
section
open MeasureTheory Set Filter Topology WinterBridge WinterStar WinterVariation WinterModes
  WinterVolume WinterVolume.Frequencies
open scoped RealInnerProductSpace
noncomputable section
namespace WinterHilbert.Cube
set_option maxHeartbeats 1650000
variable {V E W : Type} [Fintype V] [Nonempty V] [Fintype E]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    (D : Cube V E W)

local notation "I" => Fin (Module.finrank ℝ W)
local notation "Idx" => Index (J V) (Fin (Module.finrank ℝ W))

omit [Fintype E] in
theorem pack_zero (c : V → ℝ) :
    D.pack ℝ (fun i => c i • lp W D.t 0) =
      D.K (fun i => c i * (Real.sqrt (lengthSq D.t (0 : I → ℕ)))⁻¹) := by
  rw [K_eq]
  unfold fields
  apply congrArg (D.pack ℝ)
  funext i
  apply Lp.ext
  apply (Lp.coeFn_smul _ _).trans
  apply EventuallyEq.trans _ (MemLp.coeFn_toLp (D.mem (continuous_const (y:=
    c i * (Real.sqrt (lengthSq D.t (0 : I → ℕ)))⁻¹)))).symm
  filter_upwards [lp_ae (W:=W) D.t 0] with y hy
  simp [hy,normal,mode,arg]

omit [Fintype E] in
theorem K_expand (c : V → ℝ) :
    ∃ a : J V → ℝ, D.K c = ∑ j, a j • D.tensor j (lp W D.t 0) := by
  let z := Real.sqrt (lengthSq D.t (0 : I → ℕ))
  have p : z ≠ 0 := (Real.sqrt_pos.mpr (length_pos _ _)).ne'
  obtain ⟨a,h⟩ := D.expand (fun i => c i * z) (lp W D.t 0)
  rw [pack_zero] at h
  have E : (fun i => c i * z * z⁻¹) = c := by funext i; rw [mul_inv_cancel_right₀ p]
  exact ⟨a,by rw [← h]; exact congrArg D.K E.symm⟩

theorem scalar_zeroMode (k : Idx) (c : V → ℝ) :
    ⟪D.X ℝ (D.scalar k),D.X ℝ (D.K c)⟫ = 0 := by
  obtain ⟨a,h⟩ := D.K_expand c
  rw [h,map_sum,inner_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul]
  apply Eq.trans (real_inner_smul_right (D.X ℝ (D.scalar k))
    (D.X ℝ (D.tensor j (lp W D.t 0))) (a j))
  rw [scalar,tensor_inner,
    orthonormal_iff_ite.mp (lp_orthonormal W D.t),ite_eq_right k.property,mul_zero,mul_zero]

omit [Fintype E] in
theorem scalar_total :
    Dense (Submodule.span ℝ (Set.range D.K ∪ Set.range D.scalar) : Set (D.H ℝ)) := by
  apply D.tensor_total (lp W D.t) (lp_dense W D.t)
  intro j m
  apply Submodule.subset_span
  by_cases h : m = 0
  · subst m
    left
    exact ⟨_,(D.pack_zero (coeff j)).symm⟩
  right
  exact ⟨⟨(j,m),h⟩,rfl⟩

#print axioms scalar_zeroMode
#print axioms scalar_total

end WinterHilbert.Cube
end
end

/- Source file Formal/Lean/WinterCosineSums.lean -/
section

/-!
Coordinate calculus for finite test polynomials. Differentiability
hypotheses are kept explicit because the total Frechet derivative is
not linear on arbitrary functions.
-/
open MeasureTheory WinterBridge WinterGreen
open scoped RealInnerProductSpace
noncomputable section
namespace WinterBochner
set_option maxHeartbeats 850000
variable {W A : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {u : W → ℝ} {f : A → W → ℝ}
local notation "I" => Fin (Module.finrank ℝ W)

lemma d_scale (k : I) (a : ℝ) (hu : ContDiff ℝ 1 u) :
    d k (fun y => a * u y) = fun y => a * d k u y := by
  funext x
  unfold d
  rw [((hu.differentiable one_ne_zero x).hasFDerivAt.const_mul a).fderiv,smul_apply,smul_eq_mul]

lemma Wall.scale {t : ℕ} (h : Wall t u) (a : ℝ) (hu : ContDiff ℝ 1 u) :
    Wall t (fun y => a * u y) := by
  intro k x hx
  simp only [d_scale k a hu,h k x hx,mul_zero]

lemma grad_scale (a : ℝ) (hu : ContDiff ℝ 1 u) (x : W) :
    grad (fun y => a * u y) x = a • grad u x := by
  rw [← grad_basis,← grad_basis u,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [d_scale i a hu,smul_smul]

lemma negLap_scale (a : ℝ) (hu : ContDiff ℝ 2 u) (x : W) :
    negLap (fun y => a * u y) x = a * negLap u x := by
  unfold negLap
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [d_scale i a (hu.of_le (by norm_num)),d_scale i a (d_C1 i hu),mul_neg]

lemma d_sum (s : Finset A) (k : I) (hf : ∀ i, ContDiff ℝ 1 (f i)) :
    d k (fun y => ∑ i ∈ s, f i y) = fun y => ∑ i ∈ s, d k (f i) y := by
  funext x
  have H := HasFDerivAt.fun_sum (u:=s) (A:=f) (A':=fun i => fderiv ℝ (f i) x)
    (fun i _ => ((hf i).differentiable one_ne_zero x).hasFDerivAt)
  unfold d
  rw [H.fderiv,sum_apply]

lemma Wall.sum {t : ℕ} (s : Finset A) (h : ∀ i, Wall t (f i))
    (hf : ∀ i, ContDiff ℝ 1 (f i)) :
    Wall t (fun y => ∑ i ∈ s, f i y) := by
  intro k x hx
  rw [d_sum s k hf]
  exact Finset.sum_eq_zero fun i _ => h i k x hx

lemma grad_sum (s : Finset A) (hf : ∀ i, ContDiff ℝ 1 (f i)) (x : W) :
    grad (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, grad (f i) x := by
  have H := HasFDerivAt.fun_sum (u:=s) (A:=f) (A':=fun i => fderiv ℝ (f i) x)
    (fun i _ => ((hf i).differentiable one_ne_zero x).hasFDerivAt)
  unfold grad
  rw [H.fderiv,map_sum]

lemma negLap_sum (s : Finset A) (hf : ∀ i, ContDiff ℝ 2 (f i)) (x : W) :
    negLap (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, negLap (f i) x := by
  unfold negLap
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [d_sum s k (fun i => (hf i).of_le (by norm_num)),
    d_sum s k (fun i => d_C1 k (hf i)),Finset.sum_neg_distrib]

#print axioms Wall.scale
#print axioms Wall.sum
#print axioms grad_scale
#print axioms grad_sum
#print axioms negLap_scale
#print axioms negLap_sum
end WinterBochner
end
end

/- Source file Formal/Lean/WinterModePolynomial.lean -/
section

/-!
Test polynomials parametrised by the ordinary negative Laplacian
coefficients. The label functions χ do not need to be orthogonal for
the calculus. Orthogonality becomes relevant when cutting frequencies.
-/
open MeasureTheory WinterBridge WinterGreen WinterBochner WinterModes WinterVolume.Frequencies
open scoped RealInnerProductSpace
noncomputable section
namespace WinterPolynomial
set_option maxHeartbeats 150000
variable {W J V : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]

def atom (t : ℕ) (χ : J → V → ℝ) (k : Index J (Fin (Module.finrank ℝ W))) (i : V) (x : W) :=
  χ k.val.1 i * normal (W:=W) t k.val.2 x

def primitive (t : ℕ) (χ : J → V → ℝ) (k : Index J (Fin (Module.finrank ℝ W))) (i : V) (x : W) :=
  multiplier (radius t) k ^ 2 * atom (W:=W) t χ k i x

def poly (t : ℕ) (χ : J → V → ℝ) (l : Index J (Fin (Module.finrank ℝ W)) →₀ ℝ) (i : V) (x : W) :=
  ∑ k ∈ l.support, l k * primitive (W:=W) t χ k i x

variable (t : ℕ) (χ : J → V → ℝ) (k : Index J (Fin (Module.finrank ℝ W))) (l : Index J (Fin (Module.finrank ℝ W)) →₀ ℝ) (i : V) (x : W)

lemma atom_smooth (p : WithTop ℕ∞) :
    ContDiff ℝ p (atom (W:=W) t χ k i) :=
  contDiff_const.mul (normal_smooth (W:=W) t k.val.2 p)

lemma primitive_smooth (p : WithTop ℕ∞) :
    ContDiff ℝ p (primitive (W:=W) t χ k i) :=
  contDiff_const.mul (atom_smooth (W:=W) t χ k i p)

theorem poly_smooth (p : WithTop ℕ∞) :
    ContDiff ℝ p (poly (W:=W) t χ l i) :=
  ContDiff.sum fun k _ => contDiff_const.mul (primitive_smooth (W:=W) t χ k i p)

lemma atom_wall : Wall t (atom (W:=W) t χ k i) :=
  (normal_wall (W:=W) t k.val.2).scale _ (normal_smooth (W:=W) t k.val.2 1)

lemma primitive_wall : Wall t (primitive (W:=W) t χ k i) :=
  (atom_wall (W:=W) t χ k i).scale _ (atom_smooth (W:=W) t χ k i 1)

theorem poly_wall : Wall t (poly (W:=W) t χ l i) :=
  Wall.sum l.support (fun k => (primitive_wall (W:=W) t χ k i).scale (l k)
    (primitive_smooth (W:=W) t χ k i 1))
    (fun k => contDiff_const.mul (primitive_smooth (W:=W) t χ k i 1))

lemma atom_negLap :
    negLap (atom (W:=W) t χ k i) x = eigen (radius t) k * atom (W:=W) t χ k i x := by
  unfold atom
  rw [negLap_scale _ (normal_smooth (W:=W) t k.val.2 2),normal_negLap]
  unfold eigen
  ring

lemma primitive_negLap : negLap (primitive (W:=W) t χ k i) x = atom (W:=W) t χ k i x := by
  unfold primitive
  rw [negLap_scale _ (atom_smooth (W:=W) t χ k i 2),atom_negLap,
    ← mul_assoc,normalise (radius_pos t),one_mul]

lemma atom_grad :
    grad (atom (W:=W) t χ k i) x = χ k.val.1 i • grad (normal (W:=W) t k.val.2) x :=
  grad_scale _ (normal_smooth (W:=W) t k.val.2 1) x

lemma primitive_grad : grad (primitive (W:=W) t χ k i) x =
    multiplier (radius t) k ^ 2 • grad (atom (W:=W) t χ k i) x :=
  grad_scale _ (atom_smooth (W:=W) t χ k i 1) x

theorem poly_negLap :
    negLap (poly (W:=W) t χ l i) x = ∑ j ∈ l.support, l j * atom (W:=W) t χ j i x := by
  unfold poly
  rw [negLap_sum l.support (f:=fun k y => l k * primitive (W:=W) t χ k i y)
      (fun j => contDiff_const.mul (primitive_smooth (W:=W) t χ j i 2))]
  apply Finset.sum_congr rfl
  intro j _
  rw [negLap_scale _ (primitive_smooth (W:=W) t χ j i 2),primitive_negLap]

theorem poly_grad : grad (poly (W:=W) t χ l i) x =
    ∑ j ∈ l.support, l j • (multiplier (radius t) j ^ 2 • grad (atom (W:=W) t χ j i) x) := by
  unfold poly
  rw [grad_sum l.support (f:=fun k y => l k * primitive (W:=W) t χ k i y)
      (fun j => contDiff_const.mul (primitive_smooth (W:=W) t χ j i 1))]
  apply Finset.sum_congr rfl
  intro j _
  rw [grad_scale _ (primitive_smooth (W:=W) t χ j i 1),primitive_grad]

theorem lap_coeff :
    (fun i => negLap (poly (W:=W) t χ l i)) =
      Finsupp.linearCombination ℝ (atom (W:=W) t χ) l := by
  funext i x
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,poly_negLap]

theorem grad_coeff :
    (fun i => grad (poly (W:=W) t χ l i)) =
      Finsupp.linearCombination ℝ (fun j : Index J (Fin (Module.finrank ℝ W)) => fun i =>
        multiplier (radius t) j ^ 2 • grad (atom (W:=W) t χ j i)) l := by
  funext i x
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply,poly_grad]

#print axioms atom_negLap
#print axioms primitive_negLap
#print axioms poly_wall
#print axioms poly_smooth
#print axioms poly_grad
#print axioms poly_negLap
#print axioms lap_coeff
#print axioms grad_coeff
end WinterPolynomial
end
end

/- Source file Formal/Lean/WinterDifferential.lean -/
section

/-!
Gradients of scalar cosine modes in the unweighted space. The
ordinary Green formula is the zero-potential special case of the
weighted one. The scalar and vector Hilbert spaces may have different
dimensions.
-/
open Set MeasureTheory WinterBridge WinterBochner WinterModes WinterVolume.Frequencies
open scoped RealInnerProductSpace
noncomputable section
namespace WinterHilbert.Cube
set_option maxHeartbeats 850000
variable {V E W : Type} [Fintype V] [Nonempty V] [Fintype E]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    (D : Cube V E W)

def gradLp (m : Fin (Module.finrank ℝ W) → ℕ) : D.Z W :=
  (D.mem (grad_cont (normal_smooth (W:=W) D.t m 1))).toLp _

omit [Fintype V] [Nonempty V] [Fintype E] in
lemma gradLp_ae (m : Fin (Module.finrank ℝ W) → ℕ) :
    ⇑(D.gradLp m) =ᵐ[flat W D.t] grad (normal D.t m) :=
  (D.mem (grad_cont (normal_smooth (W:=W) D.t m 1))).coeFn_toLp

omit [Fintype V] [Nonempty V] [Fintype E] in
lemma gradLp_inner (m q : Fin (Module.finrank ℝ W) → ℕ) :
    ⟪D.gradLp m,D.gradLp q⟫ =
      ((Real.pi / (2 * radius D.t))^2 * ∑ i, (q i : ℝ)^2) *
        ⟪lp W D.t m,lp W D.t q⟫ := by
  let eigq := (Real.pi / (2 * radius D.t))^2 * ∑ i, (q i : ℝ)^2
  have H := green D.t (fun _ : W => 0) (normal D.t q) (normal D.t m)
    contDiff_const (normal_smooth D.t q 2) (normal_smooth D.t m 1) (normal_wall D.t q)
  have dz (x : W) : fderiv ℝ (fun _ : W => (0:ℝ)) x = 0 := (hasFDerivAt_const _ _).fderiv
  simp only [dz,zero_apply,add_zero,neg_zero,Real.exp_zero,mul_one,normal_negLap] at H
  rw [real_inner_comm,L2.inner_def,L2.inner_def]
  calc
    _ = ∫ x in box W D.t, ⟪grad (normal D.t q) x,grad (normal D.t m) x⟫ := by
      apply integral_congr_ae
      filter_upwards [D.gradLp_ae m,D.gradLp_ae q] with x hx hy
      rw [hx,hy]
    _ = eigq * ∫ x in box W D.t, normal D.t q x * normal D.t m x := by
      rw [← integral_const_mul,← H]
      apply integral_congr_ae
      exact ae_of_all _ fun x => mul_assoc _ _ _
    _ = _ := by
      apply congrArg (eigq * ·)
      apply integral_congr_ae
      filter_upwards [lp_ae (W:=W) D.t m,lp_ae (W:=W) D.t q] with x hx hy
      rw [hx,hy,Real.inner_apply,mul_comm]

def differential (k : Index (J V) (Fin (Module.finrank ℝ W))) : D.U W :=
  D.X W (D.tensor k.val.1 (D.gradLp k.val.2))

theorem differential_tensor (k l : Index (J V) (Fin (Module.finrank ℝ W))) :
    ⟪D.differential k,D.differential l⟫ =
      eigen (radius D.t) l *
      ⟪D.X ℝ (D.tensor k.val.1 (lp W D.t k.val.2)),
       D.X ℝ (D.tensor l.val.1 (lp W D.t l.val.2))⟫ := by
  rw [differential,differential,D.tensor_inner,D.tensor_inner,D.gradLp_inner,eigen]
  ring

theorem differential_green (k l : Index (J V) (Fin (Module.finrank ℝ W))) :
    ⟪D.differential k,D.differential l⟫ =
      eigen (radius D.t) l * ⟪D.X ℝ (D.scalar k),D.X ℝ (D.scalar l)⟫ :=
  D.differential_tensor k l

#print axioms differential_green
#print axioms gradLp_inner
#print axioms differential_tensor
end WinterHilbert.Cube
end
end

/- Source file Formal/Lean/WinterNeumannCube.lean -/
section
open MeasureTheory Set Filter Topology WinterBridge WinterStar WinterVariation WinterModes
  WinterVolume WinterVolume.Frequencies
open scoped RealInnerProductSpace
noncomputable section
namespace WinterHilbert.Cube
set_option maxHeartbeats 1650000
variable {V E W : Type} [Fintype V] [Nonempty V] [Fintype E]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    (D : Cube V E W)

local notation "I" => Fin (Module.finrank ℝ W)
local notation "Idx" => Index (J V) (Fin (Module.finrank ℝ W))

/-- The nonzero cosine modes, their Neumann gradients, and the change
between weighted and ordinary norms on the same closed cube. -/
def solver (B : D.H W →L[ℝ] D.H ℝ) :
    Neumann D.K (D.H W) (D.U ℝ) (D.U W) Idx :=
  ofCube (radius_pos D.t) D.K (D.X ℝ).toContinuousLinearMap
    (D.X W).symm.toContinuousLinearMap B D.scalar D.differential
    D.scalar_orthonormal D.differential_green D.scalar_zeroMode D.scalar_total

variable (B : D.H W →L[ℝ] D.H ℝ)

theorem solver_slope (k : Idx) :
    (D.solver B).slope k =
      (D.X W).symm ((WinterVolume.Frequencies.multiplier (radius D.t) k)^2 • D.differential k) := by
  change (D.X W).symm (WinterVolume.Frequencies.multiplier (radius D.t) k •
    WinterVolume.Frequencies.multiplier (radius D.t) k • D.differential k) = _
  rw [smul_smul,sq]

theorem solver_grad_coeff (u : Neumann.Poly (V → ℝ) Idx) :
    (D.solver B).grad u =
      (D.X W).symm (Finsupp.linearCombination ℝ
        (fun k : Idx => (WinterVolume.Frequencies.multiplier (radius D.t) k)^2 • D.differential k) u.2) := by
  change Finsupp.linearCombination ℝ (D.solver B).slope u.2 = _
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,solver_slope,map_sum,map_smul]

theorem solver_T_coeff (u : Neumann.Poly (V → ℝ) Idx) :
    (D.solver B).T u = Finsupp.linearCombination ℝ D.scalar u.2 + B ((D.solver B).grad u) := by
  apply add_right_cancel (b:=D.K u.1)
  rw [(D.solver B).split]
  change D.K u.1 + Finsupp.linearCombination ℝ D.scalar u.2 + B ((D.solver B).grad u) = _
  abel

#print axioms solver
#print axioms solver_grad_coeff
#print axioms solver_T_coeff

end WinterHilbert.Cube
end
end

/- Source file Formal/Lean/WinterFieldSums.lean -/
section

/-!
Reading a finite linear combination of continuous fields in the
space of differences of potential functions on the cube.
-/
open Set MeasureTheory WinterBridge
open scoped RealInnerProductSpace
noncomputable section
namespace WinterHilbert.Cube
set_option maxHeartbeats 850000
variable {V E W A F : Type} [Fintype V] [Nonempty V] [Fintype E]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : Cube V E W)

omit [Fintype V] [Fintype E] [Nonempty V] in
lemma take_combination (l : A →₀ ℝ)
    {U : V → W → F} (h : ∀ i, Continuous (U i))
    {f : A → V → W → F} (hf : ∀ j i, Continuous (f j i))
    (eq : U = Finsupp.linearCombination ℝ f l) :
    D.take h = ∑ j ∈ l.support, l j • D.take (hf j) := by
  funext i
  rw [Finset.sum_apply]
  apply Lp.ext
  have E : ∀ᵐ x ∂flat W D.t, ∀ j ∈ l.support,
      (l j • D.take (hf j) i : D.Z F) x = l j • f j i x := by
    refine l.support.eventually_all.mpr ?_
    intro j _
    filter_upwards [Lp.coeFn_smul (l j) (D.take (hf j) i),
      (D.mem (hf j i)).coeFn_toLp] with x hx hy
    rw [hx,Pi.smul_apply]
    exact congrArg (l j • ·) hy
  refine Filter.EventuallyEq.trans (D.mem (h i)).coeFn_toLp ?_
  refine Filter.EventuallyEq.trans ?_
    (Lp.coeFn_fun_finsetSum l.support (fun j => (l j • D.take (hf j)) i)).symm
  filter_upwards [E] with x hx
  simp only [eq,Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply]
  exact Finset.sum_congr rfl fun j hj => (hx j hj).symm

omit [Fintype E] in
lemma fields_combination (l : A →₀ ℝ)
    {U : V → W → F} (h : ∀ i, Continuous (U i))
    {f : A → V → W → F} (hf : ∀ j i, Continuous (f j i))
    (eq : U = Finsupp.linearCombination ℝ f l) :
    D.fields h = Finsupp.linearCombination ℝ (fun j => D.fields (hf j)) l := by
  unfold fields
  rw [D.take_combination l h hf eq,map_sum]
  simp only [map_smul,Finsupp.linearCombination_apply,Finsupp.sum]

omit [Fintype E] in
lemma fields_scale (c : ℝ) {U : V → W → F} (h : ∀ i, Continuous (U i)) :
    D.fields (U:=fun i y => c • U i y) (fun i => (h i).const_smul c) = c • D.fields h := by
  unfold fields
  rw [← map_smul]
  apply congrArg (D.pack F)
  funext i
  exact MemLp.toLp_const_smul c (D.mem (h i))

omit [Fintype E] in
lemma fields_tensor (j : J V) {f : W → F} (h : Continuous f) :
    D.fields (U:=fun i y => coeff j i • f y)
        (fun i => h.const_smul (coeff j i)) =
      D.tensor j ((D.mem h).toLp _) := by
  change D.pack F _ = D.pack F (fun i => coeff j i • (D.mem h).toLp f)
  apply congrArg (D.pack F)
  funext i
  exact MemLp.toLp_const_smul (coeff j i) (D.mem h)

#print axioms fields_combination
#print axioms fields_scale
#print axioms fields_tensor
end WinterHilbert.Cube
end
end

/- Source file Formal/Lean/WinterPolyFields.lean -/
section

/-!
The actual polynomial tests in the Hilbert spaces of the cube.
The input coefficients are those of the negative Laplacian. Passing
to the gradient therefore introduces the square of the multiplier.
-/
open Set MeasureTheory WinterBridge WinterBochner WinterModes WinterVolume.Frequencies
  WinterPolynomial
open scoped RealInnerProductSpace
noncomputable section
namespace WinterHilbert.Cube
set_option maxHeartbeats 850000
variable {V E W : Type} [Fintype V] [Nonempty V] [Fintype E]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    (D : Cube V E W)
local notation "Idx" => Index (J V) (Fin (Module.finrank ℝ W))

omit [Fintype E] in
lemma fields_congr {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {U Z : V → W → F} (h : ∀ i, Continuous (U i)) (k : ∀ i, Continuous (Z i))
    (eq : ∀ i x, U i x = Z i x) : D.fields h = D.fields k := by
  have E : U = Z := funext fun i => funext (eq i)
  subst Z
  rfl

omit [Fintype E] in
lemma atom_fields (k : Idx) :
    D.fields (fun i => (atom_smooth (W:=W) D.t coeff k i 1).continuous) = D.scalar k :=
  D.fields_tensor k.val.1 (normal_smooth (W:=W) D.t k.val.2 1).continuous

omit [Fintype E] in
lemma atom_gradient (k : Idx) :
    D.gradient (fun i => atom_smooth (W:=W) D.t coeff k i 1) =
      (D.X W).symm (D.differential k) := by
  rw [differential,ContinuousLinearEquiv.symm_apply_apply]
  refine Eq.trans ?_ (D.fields_tensor k.val.1
    (grad_cont (normal_smooth (W:=W) D.t k.val.2 1)))
  apply D.fields_congr
  intro i x
  exact atom_grad D.t coeff k i x

omit [Fintype E] in
theorem poly_lap (l : Idx →₀ ℝ) :
    D.fields (fun i => negLap_cont (poly_smooth (W:=W) D.t coeff l i 2)) =
      Finsupp.linearCombination ℝ D.scalar l := by
  rw [D.fields_combination l _
    (fun j i => (atom_smooth (W:=W) D.t coeff j i 1).continuous)
    (lap_coeff (W:=W) D.t coeff l)]
  simp_rw [D.atom_fields]

omit [Fintype E] in
theorem poly_gradient (l : Idx →₀ ℝ) :
    D.gradient (fun i => poly_smooth (W:=W) D.t coeff l i 1) =
      Finsupp.linearCombination ℝ (fun k : Idx =>
        WinterVolume.Frequencies.multiplier (radius D.t) k ^ 2 • (D.X W).symm (D.differential k)) l := by
  let G := fun j : Idx => fun i => grad (atom (W:=W) D.t coeff j i)
  have hc (j : Idx) (i : V) : Continuous (G j i) :=
    grad_cont (atom_smooth (W:=W) D.t coeff j i 1)
  have eq (j : Idx) : D.fields (hc j) = (D.X W).symm (D.differential j) :=
    D.atom_gradient j
  let a := fun j : Idx => WinterVolume.Frequencies.multiplier (radius D.t) j ^ 2
  have H (j : Idx) (i : V) : Continuous (a j • G j i) := (hc j i).const_smul (a j)
  have T (j : Idx) : D.fields (H j) = a j • (D.X W).symm (D.differential j) := by
    rw [← eq j]
    exact D.fields_scale (a j) (hc j)
  exact (D.fields_combination l (fun i => grad_cont (poly_smooth (W:=W) D.t coeff l i 1))
    H (grad_coeff (W:=W) D.t coeff l)).trans
      (congrArg (fun h => Finsupp.linearCombination ℝ h l) (funext T))

#print axioms atom_fields
#print axioms atom_gradient
#print axioms poly_lap
#print axioms poly_gradient
end WinterHilbert.Cube
end
end

/- Source file Formal/Lean/WinterSolver.lean -/
section
open MeasureTheory Set Filter Topology WinterBridge WinterStar WinterVariation WinterModes
  WinterVolume WinterVolume.Frequencies
open scoped RealInnerProductSpace
noncomputable section
namespace WinterHilbert.Cube
set_option maxHeartbeats 1650000
variable {V E W : Type} [Fintype V] [Nonempty V] [Fintype E]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    (D : Cube V E W)

local notation "I" => Fin (Module.finrank ℝ W)
local notation "Idx" => Index (J V) (Fin (Module.finrank ℝ W))

open WinterBochner WinterPolynomial
variable (B : D.H W →L[ℝ] D.H ℝ) (u : Neumann.Poly (V → ℝ) (Index (J V) (Fin (Module.finrank ℝ W))))

theorem solver_grad :
    (D.solver B).grad u =
      D.gradient (fun i => poly_smooth (W:=W) D.t coeff u.2 i 1) := by
  rw [solver_grad_coeff,poly_gradient]
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]

theorem solver_T :
    (D.solver B).T u =
      D.fields (fun i => negLap_cont (poly_smooth (W:=W) D.t coeff u.2 i 2)) +
        B (D.gradient (fun i => poly_smooth (W:=W) D.t coeff u.2 i 1)) := by
  rw [solver_T_coeff,solver_grad,poly_lap]

#print axioms solver_grad
#print axioms solver_T

end WinterHilbert.Cube
end
end

/- Source file Formal/Lean/WinterPairTests.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner WinterVariation Winter.Fibres
open scoped RealInnerProductSpace
noncomputable section
namespace WinterPair
set_option maxHeartbeats 850000
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

open WinterStar WinterTangential WinterInterface WinterPolar
variable {E : Type} [Fintype E] [DecidableEq E]

omit [Fintype V] [DecidableEq V] [Nonempty V] [MeasurableSpace W] [BorelSpace W]
  [FiniteDimensional ℝ W] in
theorem lift_test (e f : E → V) (r : V → W) (b : V → ℝ)
    (h : E → W → ℝ) (v : V → W → ℝ) (hv : ∀ i, ContDiff ℝ 1 (v i))
    (eq : ∀ u, h u = v (e u) - v (f u)) (m : ℕ) :
    ∃ U : V → W → ℝ, (∀ j, ContDiff ℝ 1 (U j)) ∧ ∀ u x,
      WinterInterface.test (S e f r b) (edge e f r) (z e f r b) h m u x =
        U (e u) x - U (f u) x := by
  let P := project (edge e f r) (z e f r b)
  refine ⟨fun i => WinterTangential.extend (S e f r b) P m (v i),fun j =>
    extend_C1 _ _ (smooth e f r b) (proj_smooth _ _) m (hv j),?_⟩
  intro u x
  rw [WinterInterface.test,eq,extend_sub]
  rfl

omit [Fintype V] [DecidableEq V] [Nonempty V] [MeasurableSpace W] [BorelSpace W]
  [FiniteDimensional ℝ W] in
theorem difference (e f : E → V) (r v : V → W) (b d : V → ℝ) (m : ℕ) :
    ∃ U : V → W → ℝ, (∀ j, ContDiff ℝ 1 (U j)) ∧ ∀ u x,
      WinterInterface.test (S e f r b) (edge e f r) (z e f r b)
        (WinterVariation.test e f v d) m u x = U (e u) x - U (f u) x := by
  apply lift_test e f r b _ (fun j x => ⟪v j,x⟫ + d j)
  · exact fun j => (innerSL ℝ (v j)).contDiff.add contDiff_const
  intro u
  funext x
  simp only [WinterVariation.test,edge,Pi.sub_apply,inner_sub_left]
  ring

omit [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W] in
theorem all_bump (w : W) (ε : ℝ) : ContDiff ℝ 1 (WinterBump.bump w ε) := by
  by_cases h : ε = 0
  · have c : WinterBump.bump w ε = fun _ => 1 := by ext; simp [WinterBump.bump,h]
    rw [c]; exact contDiff_const
  have c : WinterBump.bump w ε = WinterBump.bump w |ε| := by
    ext; simp [WinterBump.bump,div_pow,sq_abs]
  rw [c]
  exact WinterBump.smooth _ (abs_pos.mpr h)

omit [Fintype V] [Nonempty V] [MeasurableSpace W] [BorelSpace W]
  [FiniteDimensional ℝ W] in
theorem perturb_diff {e f : E → V} (L : Edges e f) (r v : V → W) (b d : V → ℝ)
    (i : V) {ψ : W → ℝ} (hψ : ContDiff ℝ 1 ψ) (t : ℝ) (m : ℕ) :
    ∃ U : V → W → ℝ, (∀ j, ContDiff ℝ 1 (U j)) ∧ ∀ u x,
      WinterInterface.test (S e f r b) (edge e f r) (z e f r b)
        (fun a => perturb (WinterVariation.test e f v d a) (direction e f i ψ a) t)
        m u x = U (e u) x - U (f u) x := by
  let F (j : V) (x : W) := ⟪v j,x⟫ + d j - (if j = i then t * ψ x else 0)
  apply lift_test e f r b _ F
  · intro j
    have hc : ContDiff ℝ 1 (fun x => ⟪v j,x⟫ + d j) :=
      (innerSL ℝ (v j)).contDiff.add contDiff_const
    by_cases h : j = i
    · simp only [F,h] at hc ⊢
      exact hc.sub (contDiff_const.mul hψ)
    simp only [F,ite_eq_right h, sub_zero]
    exact hc
  intro u
  funext x
  have ne := L.distinct u
  by_cases a : e u = i
  · have q : f u ≠ i := fun h => ne (a.trans h.symm)
    simp only [F, Pi.sub_apply,perturb,WinterVariation.test,edge,inner_sub_left,
      direction,ite_eq_left a,ite_eq_right q]
    ring
  by_cases q : f u = i <;>
    simp only [F, Pi.sub_apply,perturb,WinterVariation.test,edge,inner_sub_left,
      direction,ite_eq_right a,q, ↓reduceIte] <;> ring

omit [Fintype V] [Nonempty V] [MeasurableSpace W] [BorelSpace W]
  [FiniteDimensional ℝ W] in
theorem perturbed {e f : E → V} (L : Edges e f) (r v : V → W) (b d : V → ℝ)
    (i : V) (w : W) (ε t : ℝ) (m : ℕ) :
    ∃ U : V → W → ℝ, (∀ j, ContDiff ℝ 1 (U j)) ∧ ∀ u x,
      WinterInterface.test (S e f r b) (edge e f r) (z e f r b)
        (fun a => perturb (WinterVariation.test e f v d a)
          (direction e f i (WinterBump.bump w ε) a) t) m u x =
        U (e u) x - U (f u) x :=
  perturb_diff L r v b d i (all_bump w ε) t m

#print axioms difference
#print axioms perturbed

end WinterPair
end
end

/- Source file Formal/Lean/WinterBulkLink.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner WinterSlice Winter.Fibres
open scoped RealInnerProductSpace
noncomputable section
namespace WinterBridge
open WinterCurtain WinterVariation WinterStar WinterBounds WinterPair
open WinterCells WinterWedge
set_option maxHeartbeats 1300000
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
open WinterTangential WinterInterface WinterPolar
variable {α : V → ℝ} {r : ℝ → V → W} {b : ℝ → V → ℝ} {s : ℝ}
    {k : ℕ} {l : Path α r b}

theorem applied (hs : s ∈ I) (q : Sheet l s (Fin k)) (L : Edges q.e q.f)
    (mat : ∀ u, q.μ u = surfaces l hs (q.e u) (q.f u))
    (A : ∀ u, WinterInterface.Chart V W (q.μ u))
    (rep : ∀ u, (A u).ν = ν (r s) (b s) (q.e u) (q.f u))
    (H : ∀ u, Admissible (A u) (fun x => 1+‖x‖^2))
    (est : Bulk (r s) (b s)) : ∃ c : WinterVariation.Chart l s W, Analytic c hs := by
  let scores := S q.e q.f (r s) (b s)
  let Z := z q.e q.f (r s) (b s)
  let R := edge q.e q.f (r s)
  let T := WinterInterface.test scores R Z
  have sm := WinterPair.smooth q.e q.f (r s) (b s)
  have bd := WinterPair.bounded q.e q.f (r s) (b s)
  have aff (u : Fin k) (x : W) :
      h q u x = ⟪edge q.e q.f (l.vel s) u,x⟫ + edge q.e q.f q.db u := rfl
  have sqr (m : ℕ) (u : Fin k) : Admissible (A u) (fun x => T (h q) m u x ^ 2) :=
    WinterGrowth.square sm bd aff (H u) m u
  have grad (m : ℕ) (u : Fin k) : Admissible (A u) (WinterInterface.energy (T (h q) m u)) :=
    WinterGrowth.grad sm bd aff (H u) m u
  have smoothT (m : ℕ) (u : Fin k) : ContDiff ℝ 1 (T (h q) m u) :=
    extend_C1 scores _ sm (proj_smooth R Z) m (affine_c1 (aff u))
  have use (n : ℕ) (F : Fin k → W → ℝ)
      (repr : ∃ U : V → W → ℝ, (∀ i, ContDiff ℝ 1 (U i)) ∧ ∀ u x, F u x = U (q.e u) x - U (q.f u) x)
      (ok : ∀ u, Admissible (A u) (fun x => F u x ^ 2) ∧
        Admissible (A u) (WinterInterface.energy (F u))) :
      ∃ c : V → ℝ, (∑ u, ∫ x, (F u x + edge q.e q.f c u)^2 ∂(A u).ν n) ≤
          ∑ u, ∫ x, WinterInterface.energy (F u) x ∂(A u).ν n := by
    simp_rw [rep]
    exact est k _ _ L n F repr (fun u => by rw [←rep]; exact (ok u).1.1 n)
      (fun u => by rw [←rep]; exact (ok u).2.1 n)
  have good (u : Fin k) : ∀ᵐ x ∂q.μ u, wins scores u x ∧ project R Z u x = x := by
    rw [mat u]
    exact WinterPair.good l hs L u
  let D : WinterInterface.Input V W (edge q.e q.f : (V → ℝ) → Fin k → ℝ) q.μ R (h q) :=
    ⟨A,scores,Z,sm,good,fun u => WinterCenter.mass_admissible (A u),
      fun m u => WinterCenter.linear_admissible (A u) (smoothT m u).continuous (sqr m u),
      sqr,grad,fun m n => use n _ (difference q.e q.f (r s) (l.vel s) (b s) q.db m)
        (fun u => ⟨sqr m u,grad m u⟩)⟩
  refine ⟨⟨k,q,D⟩,L,mat,bd,?_⟩
  intro i w ε he t m n
  let ψ := direction q.e q.f i (WinterBump.bump w ε)
  have ok := WinterBounds.compact (WinterBump.smooth w he) (WinterBump.compact w he)
  apply use n (T (fun u => perturb (h q u) (ψ u) t) m)
    (perturbed L (r s) (l.vel s) (b s) q.db i w ε t m)
  intro u
  unfold T WinterInterface.test
  rw [extend_perturb]
  exact perturb_admissible (smoothT m u)
    (extension sm bd R Z m (dir_bound (e:=q.e) (f:=q.f) ok i u)) t (sqr m u) (grad m u)

#print axioms applied
end WinterBridge
end
end

/- Source file Formal/Lean/WinterUpward.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Winter.Fibres.Gaps
set_option maxHeartbeats 850000
variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype J] [DecidableEq J] (P : Gaps J E)

def Leads (i : J) (y : E) (q : ℝ) : Prop :=
  ∀ k, P.score k y q ≤ P.score i y q

theorem next_tie {i : J} {y : E} {q : ℝ} (hi : P.Leads i y q)
    (up : ∃ k, P.a i < P.a k) :
    ∃ j t, P.a i < P.a j ∧ P.Leads i y t ∧ P.Leads j y t ∧
        0 < P.faceDensity i j y := by
  let G := P.versus i
  let S := Finset.univ.filter fun k => P.a i < P.a k
  have hS : S.Nonempty := by
    obtain ⟨k,hk⟩ := up
    exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  obtain ⟨j,hj,best⟩ := S.exists_min_image (G.level y) hS
  have inc := (Finset.mem_filter.mp hj).2
  have neg : G.a j < 0 := sub_neg.mpr inc
  let t := G.level y j
  have res (k) (u) : G.score k y u = P.score i y u - P.score k y u :=
    P.versus_score i k y u
  have lo : q ≤ t := by
    have hu : 0 ≤ G.score j y q := (res _ _).symm ▸ sub_nonneg.mpr (hi j)
    rw [G.residual neg.ne] at hu
    exact le_of_not_gt fun h => (mul_neg_of_neg_of_pos neg (sub_pos.mpr h)).not_ge hu
  have lead : P.Leads i y t := by
    intro k
    apply sub_nonneg.mp
    rw [← res]
    rcases lt_or_ge (P.a i) (P.a k) with hk|hk
    · have hneg : G.a k < 0 := sub_neg.mpr hk
      rw [G.residual hneg.ne]
      exact mul_nonneg_of_nonpos_of_nonpos hneg.le
        (sub_nonpos.mpr (best k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)))
    · have start : 0 ≤ G.score k y q := by rw [res];exact sub_nonneg.mpr (hi k)
      have pos : 0 ≤ G.a k := sub_nonneg.mpr hk
      exact start.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left lo pos))
  have tie : P.score i y t = P.score j y t := by
    apply sub_eq_zero.mp
    rw [← res, G.residual neg.ne, show G.level y j = t from rfl, sub_self,mul_zero]
  refine ⟨j,t,inc,lead,fun k => (lead k).trans_eq tie,?_⟩
  have win : G.wins ((others i).erase j) y t = 1 := by
    refine Finset.prod_eq_one fun k _ => ?_
    exact ite_eq_left (by rw [res];exact sub_nonneg.mpr (lead k))
  change 0 < gaussianPDFReal 0 1 t * G.wins ((others i).erase j) y t / |P.a i-P.a j|
  rw [win,mul_one]
  exact div_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) (abs_pos.mpr (sub_ne_zero.mpr inc.ne))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem face_int (h : Function.Injective P.a) (reg : P.regular)
    {i j : J} (ne : i ≠ j) : Integrable (P.faceDensity i j) (stdGaussian E) := by
  have adj : j ∈ others i := Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ j⟩
  have m := P.direct_int (scalar (fun _ => 1)) (scalar (delta i)) h reg adj
  simpa only [show P.direct (scalar (fun _ => 1)) (scalar (delta i)) i j =
      P.faceDensity i j by
        funext y
        rw [direct_delta]
        simp [delta,ne.symm]] using m

omit [BorelSpace E] in
theorem wins_on_good {A : E → Prop} (good : ∀ᵐ y ∂stdGaussian E, A y)
    (i : J) (hp : P.probability i ≠ 0) : ∃ y q, A y ∧ P.Leads i y q := by
  by_contra fail
  apply hp
  unfold probability mass
  suffices hh : (fun z : E × ℝ => (1 + 0 * z.2) * (P.versus i).wins (others i) z.1 z.2)
      =ᵐ[(stdGaussian E).prod (gaussianReal 0 1)] (fun _ => 0) by
    rw [integral_congr_ae hh, integral_zero]
  have gg : ∀ᵐ z ∂(stdGaussian E).prod (gaussianReal 0 1), A z.1 :=
    Measure.quasiMeasurePreserving_fst.ae good
  filter_upwards [gg] with z gz
  have notall : ¬ ∀ k, P.score k z.1 z.2 ≤ P.score i z.1 z.2 :=
    fun h => fail ⟨_,_,gz,h⟩
  obtain ⟨k,hk⟩ := not_forall.mp notall
  have ne : k ≠ i := fun e => hk (by rw [e])
  have zero : (P.versus i).wins (others i) z.1 z.2 = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩) ?_
    rw [P.versus_score]
    exact ite_eq_right (mt sub_nonneg.mp hk)
  rw [zero,mul_zero]

/-- Every nonmaximal fibre slope has a strictly higher neighbour of positive weight. -/
theorem upward (h : Function.Injective P.a) (hp : ∀ i, P.probability i ≠ 0)
    (i : J) (up : ∃ k, P.a i < P.a k) :
    ∃ j, P.a i < P.a j ∧ 0 < P.weight i j := by
  have reg := P.regular_of_strict h (P.strict_of_probability h hp)
  by_contra! bad
  have good : ∀ᵐ y ∂stdGaussian E, ∀ j, P.a i < P.a j → P.faceDensity i j y = 0 := by
    apply ae_all_iff.mpr
    intro j
    by_cases hj : P.a i < P.a j
    · have ne : i ≠ j := fun e => hj.ne (congrArg P.a e)
      have wz := le_antisymm (bad j hj) (P.weight_nonneg i j)
      have z := (integral_eq_zero_iff_of_nonneg (P.density_nonneg i j)
        (P.face_int h reg ne)).mp wz
      exact z.mono fun _ eq _ => eq
    · exact ae_of_all _ fun _ t => (hj t).elim
  obtain ⟨y,q,hy,l⟩ := P.wins_on_good good i (hp i)
  obtain ⟨j,_,ha,_,_,pos⟩ := P.next_tie l up
  exact pos.ne' (hy j ha)

#print axioms next_tie
#print axioms face_int
#print axioms wins_on_good
#print axioms upward
end Winter.Fibres.Gaps
end
end
