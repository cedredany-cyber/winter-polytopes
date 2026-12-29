module
/- Daniel Kanaan, Winter Lean supplement 1.0.0. Lean module port.
   Files grouped in sections. Imports and visibility adapted for Lean 4.36.0. -/
public import Formal.Group23
public import Mathlib.Analysis.Matrix.Order
public import Formal.Group14
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

@[expose] public section

/- Source file Formal/Lean/WinterFold.lean -/
section

open Set MeasureTheory ProbabilityTheory WinterWinner
open scoped RealInnerProductSpace
noncomputable section
namespace WinterFusion
set_option maxHeartbeats 1300000
variable {V U W : Type} [Fintype V] [Fintype U] [DecidableEq U]
variable (q : V → U) (α : V → ℝ)

def grouped (u : U) := ∑ i, if q i = u then α i else 0

theorem group_sum (c : U → ℝ) :
    ∑ u, grouped q α u * c u = ∑ i, α i * c (q i) := by
  unfold grouped
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem group_one (hs : ∑ i, α i = 1) : ∑ u, grouped q α u = 1 := by
  simpa [hs] using group_sum q α (fun _ => 1)

omit [Fintype U] in
theorem grouped_pos (hq : Function.Surjective q) (ha : ∀ i, 0 < α i) (u : U) :
    0 < grouped q α u := by
  obtain ⟨i,rfl⟩ := hq u
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i,Finset.mem_univ _,by simp [ha]⟩
  split
  · exact (ha _).le
  · exact le_rfl

omit [Fintype U] in
theorem nonempty_fibre (hq : Function.Surjective q) (u : U) :
    (Finset.univ.filter fun i => q i = u).Nonempty := by
  obtain ⟨i,rfl⟩ := hq u
  exact ⟨i, by simp⟩

def maximum (hq : Function.Surjective q) (b : V → ℝ) (u : U) :=
  Finset.sup' _ (nonempty_fibre q hq u) b

omit [Fintype U] in
theorem le_max (hq : Function.Surjective q) (b : V → ℝ) (i : V) :
    b i ≤ maximum q hq b (q i) :=
  Finset.le_sup' b (show i ∈ Finset.univ.filter (fun j => q j = q i) by simp)

variable [Nonempty V] [Nonempty U] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

omit [DecidableEq U] in
theorem top_pull (hq : Function.Surjective q) (r : U → W) (c : U → ℝ) :
    top (r ∘ q) (c ∘ q) = top r c := by
  funext x
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun i _ =>
      Finset.le_sup' (fun u => ⟪r u,x⟫ + c u) (Finset.mem_univ (q i)))
  · refine Finset.sup'_le _ _ ?_
    intro u _
    obtain ⟨i,rfl⟩ := hq u
    exact Finset.le_sup' (fun i => ⟪r (q i),x⟫ + c (q i)) (Finset.mem_univ i)

theorem top_push (hq : Function.Surjective q) (r : U → W) (b : V → ℝ) :
    top r (maximum q hq b) = top (r ∘ q) b := by
  funext x
  apply le_antisymm
  · refine Finset.sup'_le _ _ ?_
    intro u _
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' (nonempty_fibre q hq u) b
    change ⟪r u,x⟫ + maximum q hq b u ≤ _
    rw [maximum, he, ← (Finset.mem_filter.mp hi).2]
    exact Finset.le_sup' (fun i => ⟪r (q i),x⟫ + b i) (Finset.mem_univ i)
  · refine Finset.sup'_le _ _ ?_
    intro i _
    exact (add_le_add_right (le_max q hq b i) _).trans
      (Finset.le_sup' (fun u => ⟪r u,x⟫ + maximum q hq b u) (Finset.mem_univ (q i)))

variable [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

/-- Merging labels with coincident sites preserves the optimized Gaussian functional. -/
theorem merged (hq : Function.Surjective q) (ha : ∀ i, 0 ≤ α i)
    (hs : ∑ i, α i = 1) (r : U → W) :
    value α (r ∘ q) = value (grouped q α) r := by
  have hp : ∀ u, 0 ≤ grouped q α u := by
    intro u
    refine Finset.sum_nonneg fun i _ => ?_
    split
    · exact ha i
    · exact le_rfl
  apply le_antisymm
  · refine le_ciInf fun c => ?_
    have H := below ha hs (r ∘ q) (c ∘ q)
    rw [cost, top_pull q hq r c] at H
    rw [cost, group_sum]
    exact H
  · refine le_ciInf fun b => ?_
    have H := below hp (group_one q α hs) r (maximum q hq b)
    rw [cost, top_push q hq r b, group_sum] at H
    rw [cost]
    exact H.trans (sub_le_sub_left (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (le_max q hq b i) (ha i)) _)

#print axioms merged
end WinterFusion
end
end

/- Source file Formal/Lean/WinterFusion.lean -/
section

open Set MeasureTheory ProbabilityTheory WinterWinner WinterFusion WinterEndpoint WinterVariation
open scoped RealInnerProductSpace
noncomputable section
namespace WinterBridge
set_option maxHeartbeats 1700000
variable {V E F : Type} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [FiniteDimensional ℝ F]
    {P : V → E} {Q : V → F} {α : V → ℝ}

/-- No injectivity of either endpoint or of the joint family is required. -/
theorem strict_fused {R : V → E} (u : Blocks P R)
    (ha : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (ne : (fun i j => ‖P i-P j‖^2) ≠ (fun i j => ‖R i-R j‖^2)) :
    StrictConcaveOn ℝ (Icc 0 1) (fun s => value α (lift P R s)) := by
  classical
  let A := Set.range (fun i => (P i,R i))
  let q : V → A := Set.rangeFactorization (fun i => (P i,R i))
  have hq : Function.Surjective q := Set.rangeFactorization_surjective
  let : Fintype A := Fintype.ofSurjective q hq
  let : Nonempty A := Nonempty.map q inferInstance
  let p : A → E := fun x => x.val.1
  let r : A → E := fun x => x.val.2
  have B : Blocks p r := {
    proj := u.proj
    left := by
      intro x
      obtain ⟨i,rfl⟩ := hq x
      exact u.left i
    right := by
      intro x
      obtain ⟨i,rfl⟩ := hq x
      exact u.right i
    orth := by
      intro x y
      obtain ⟨i,rfl⟩ := hq x
      obtain ⟨j,rfl⟩ := hq y
      exact u.orth i j }
  have inj : ∀ x y, p x = p y → r x = r y → x = y := by
    intro x y h₁ h₂
    exact Subtype.ext (Prod.ext h₁ h₂)
  have change : (fun i j => ‖p i-p j‖^2) ≠ (fun i j => ‖r i-r j‖^2) := by
    intro h
    apply ne
    funext i j
    exact congrFun (congrFun h (q i)) (q j)
  have eq : (fun s => value α (lift P R s)) =
      (fun s => value (grouped q α) (lift p r s)) := by
    funext s
    exact merged q α hq (fun i => (ha i).le) hs (lift p r s)
  rw [eq]
  exact strict_final B (grouped_pos q α hq ha) (group_one q α hs) inj change

/-- Two arbitrary finite families in possibly different Euclidean spaces. -/
theorem strict_pair (ha : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (ne : (fun i j => ‖P i-P j‖^2) ≠ (fun i j => ‖Q i-Q j‖^2)) :
    StrictConcaveOn ℝ (Icc 0 1)
      (fun s => value α (lift (left F P) (right E Q) s)) := by
  exact strict_fused (both P Q) ha hs (by simpa only [left_dist, right_dist] using ne)

#print axioms strict_fused
#print axioms strict_pair
end WinterBridge
end
end

/- Source file Formal/Lean/WinterDistances.lean -/
section

open Set MeasureTheory ProbabilityTheory WinterWinner WithLp
open scoped RealInnerProductSpace
noncomputable section
namespace WinterDistances
set_option maxHeartbeats 1300000
variable {V E F : Type} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {P : V → E} {Q : V → F} {α : V → ℝ}

def squared (P : V → E) := fun i j => ‖P i-P j‖^2

def centered (P : V → E) (k : V) := fun i => P i - P k

omit [Fintype V] in
theorem inner_eq (h : squared P = squared Q) (k i j : V) :
    ⟪centered P k i,centered P k j⟫ = ⟪centered Q k i,centered Q k j⟫ := by
  have eq (i j : V) : ‖P i-P j‖^2 = ‖Q i-Q j‖^2 := congrFun (congrFun h i) j
  have pe := norm_sub_sq_real (P i-P k) (P j-P k)
  have qe := norm_sub_sq_real (Q i-Q k) (Q j-Q k)
  rw [sub_sub_sub_cancel_right, eq, eq, eq] at pe
  rw [sub_sub_sub_cancel_right] at qe
  unfold centered
  linarith

theorem norm_eq (h : ∀ i j, ⟪P i,P j⟫ = ⟪Q i,Q j⟫) (t : EuclideanSpace ℝ V) :
    ‖∑ i, t i • P i‖ = ‖∑ i, t i • Q i‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [← real_inner_self_eq_norm_sq,sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right,h]

def scores (P : V → E) (x : E) : EuclideanSpace ℝ V := toLp 2 (fun i => ⟪P i,x⟫)

omit [Fintype V] in
theorem score_cont (P : V → E) : Continuous (scores P) :=
  (PiLp.continuous_toLp 2 (fun _ : V => ℝ)).comp
    (continuous_pi fun _ => continuous_const.inner continuous_id)

theorem dual (P : V → E) (x : E) (t : EuclideanSpace ℝ V) :
    ⟪scores P x,t⟫ = ⟪x,∑ i, t i • P i⟫ := by
  rw [PiLp.inner_apply,inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪⟪P i,x⟫,t i⟫ = _
  rw [Real.inner_apply,real_inner_smul_right,real_inner_comm (P i), mul_comm]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]

theorem characteristic (P : V → E) (t : EuclideanSpace ℝ V) :
    charFun ((stdGaussian E).map (scores P)) t =
      charFun (stdGaussian E) (∑ i, t i • P i) := by
  rw [charFun_apply,charFun_apply,
      integral_map (score_cont P).measurable.aemeasurable (by fun_prop)]
  simp only [dual]

theorem score_law (h : ∀ i j, ⟪P i,P j⟫ = ⟪Q i,Q j⟫) :
    (stdGaussian E).map (scores P) = (stdGaussian F).map (scores Q) := by
  apply Measure.ext_of_charFun
  funext t
  rw [characteristic, characteristic, charFun_stdGaussian, charFun_stdGaussian, norm_eq h t]

variable [Nonempty V]

def envelope (b : V → ℝ) (x : EuclideanSpace ℝ V) :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => x i + b i)

theorem envelope_cont (b : V → ℝ) : Continuous (envelope b) := by
  let g : V → EuclideanSpace ℝ V → ℝ := fun i x => x i + b i
  have t := Continuous.finset_sup' (f:=g) Finset.univ_nonempty
    (fun i _ => (PiLp.continuous_apply 2 (fun _ : V => ℝ) i).add continuous_const)
  simpa only [show envelope b = Finset.univ.sup' Finset.univ_nonempty g by
    funext x; rw [Finset.sup'_apply];rfl] using t

theorem translated (P : V → E) (k : V) (b : V → ℝ) :
    (∫ x, envelope b x ∂(stdGaussian E).map (scores (centered P k))) =
      ∫ x, top P b x ∂stdGaussian E := by
  rw [integral_map (score_cont _).measurable.aemeasurable
    (envelope_cont b).measurable.aestronglyMeasurable]
  have eq : (fun x => envelope b (scores (centered P k) x)) =
      (fun x => top P b x - ⟪P k,x⟫) := by
    funext x
    unfold envelope top
    rw [sub_eq_add_neg,Finset.sup'_add]
    apply Finset.sup'_congr _ rfl
    intro i _
    change ⟪P i-P k,x⟫ + b i = _
    rw [inner_sub_left]
    ring
  have a : Integrable (fun x : E => x) (stdGaussian E) := IsGaussian.integrable_id
  rw [eq,integral_sub (WinterWinner.integrable P b) (Integrable.const_inner (P k) a),
    integral_inner a]
  simp [integral_id_stdGaussian]

/-- The value depends only on the squared distances, in arbitrary ambient dimensions. -/
theorem value_eq (α : V → ℝ) (h : squared P = squared Q) : value α P = value α Q := by
  let k := Classical.arbitrary V
  unfold value
  refine iInf_congr fun b => ?_
  rw [cost,cost,← translated P k b,← translated Q k b, score_law (inner_eq h k)]

#print axioms score_law
#print axioms value_eq
end WinterDistances
end
end

/- Source file Formal/Lean/WinterEDM.lean -/
section

open Set MeasureTheory ProbabilityTheory WinterWinner WinterEndpoint WinterVariation WithLp
open scoped RealInnerProductSpace
noncomputable section
namespace WinterDistances
set_option maxHeartbeats 1700000
variable {V E F : Type}

/-- An EDM is the matrix of squared distances of an arbitrary finite-dimensional configuration. -/
inductive Realizable : (V → V → ℝ) → Prop
  | of {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : V → E) : Realizable (squared P)

def edm (V : Type) : Set (V → V → ℝ) := {D | Realizable D}

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem mix (P : V → E) (Q : V → F) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a+b = 1) :
    a • squared P + b • squared Q =
      squared (lift (left F P) (right E Q) b) := by
  funext i j
  have H := lift_d (both P Q) (show b ∈ Icc (0:ℝ) 1 from ⟨hb,by linarith⟩) i j
  rw [left_dist,right_dist,show 1-b = a by linarith] at H
  exact H.symm

theorem convex_edm (V : Type) : Convex ℝ (edm V) := by
  intro D hD D' hD' a b ha hb hab
  cases hD with
  | of P =>
    cases hD' with
    | of Q =>
      rw [mix P Q ha hb hab]
      exact Realizable.of _

variable [Fintype V] [Nonempty V]

/-- Graph of the functional defined through an arbitrary realization. -/
inductive Represents (α : V → ℝ) : (V → V → ℝ) → ℝ → Prop
  | of {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : V → E) : Represents α (squared P) (value α P)

def objective (α : V → ℝ) (D : V → V → ℝ) : ℝ :=
  sInf {y | Represents α D y}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem realizes (α : V → ℝ) (P : V → E) : objective α (squared P) = value α P := by
  have sub (D : V → V → ℝ) (y : ℝ) (h : Represents α D y) :
      D = squared P → y = value α P := by
    cases h with
    | of Q => exact value_eq α
  have eq : {y | Represents α (squared P) y} = {value α P} := by
    ext y
    constructor
    · exact fun h => sub _ y h rfl
    · intro hy
      rw [show y = value α P from hy]
      exact Represents.of _
  rw [objective,eq,csInf_singleton]

theorem strict_mix {P : V → E} {Q : V → F} {α : V → ℝ}
    (ha : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (ne : squared P ≠ squared Q) {a b : ℝ} (h₁ : 0 < a) (h₂ : 0 < b) (hab : a+b = 1) :
    a • objective α (squared P) + b • objective α (squared Q) <
      objective α (a • squared P + b • squared Q) := by
  have H := WinterBridge.strict_pair (P:=P) (Q:=Q) ha hs ne
  have L := H.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    zero_ne_one h₁ h₂ hab
  have left0 : lift (left F P) (right E Q) 0 = left F P := by
    funext i
    simp [lift]
  have right1 : lift (left F P) (right E Q) 1 = right E Q := by
    funext i
    simp [lift]
  rw [mix P Q h₁.le h₂.le hab, realizes, realizes, realizes]
  simpa only [mul_zero,smul_eq_mul,mul_one,zero_add,left0,right1,value_left,value_right] using L

/-- Strict concavity on the full Euclidean distance matrix cone.
No injectivity, centering, affine independence or dimension bound beyond finiteness. -/
theorem strict_edm {α : V → ℝ} (ha : ∀ i, 0 < α i) (hs : ∑ i, α i = 1) :
    StrictConcaveOn ℝ (edm V) (objective α) := by
  refine ⟨convex_edm V, ?_⟩
  intro D hD D' hD' ne a b h₁ h₂ hab
  cases hD with
  | of P =>
    cases hD' with
    | of Q => exact strict_mix ha hs ne h₁ h₂ hab

#print axioms realizes
#print axioms strict_edm
end WinterDistances
end
end

/- Source file Formal/Lean/WinterPSD.lean -/
section

open Set WithLp
open scoped RealInnerProductSpace MatrixOrder
noncomputable section
namespace WinterDistances
set_option maxHeartbeats 1500000
variable {V : Type} [Fintype V] {G H : Matrix V V ℝ} {w α : V → ℝ}

/-- Passage from Gram coordinates to squared distances. -/
def separation (V : Type) : Matrix V V ℝ →ₗ[ℝ] (V → V → ℝ) where
  toFun := fun G i j => G i i + G j j - 2*G i j
  map_add' := by
    intro G H
    funext i j
    simp only [Matrix.add_apply, Pi.add_apply]
    ring
  map_smul' := by
    intro a G
    funext i j
    simp only [Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply,smul_eq_mul]
    ring

omit [Fintype V] in
theorem sep_apply (G : Matrix V V ℝ) (i j : V) :
    separation V G i j = G i i + G j j - 2*G i j := rfl

theorem realize_psd (h : G.PosSemidef) :
    ∃ P : V → EuclideanSpace ℝ V, ∀ i j, ⟪P i,P j⟫ = G i j := by
  classical
  let B := CFC.sqrt G
  have sq : B * B = G := CFC.sqrt_mul_sqrt_self G h.nonneg
  have sym : B.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian
  refine ⟨fun i => toLp 2 (fun k => B k i), ?_⟩
  intro i j
  have hij := congrArg (fun M : Matrix V V ℝ => M i j) sq
  change (B*B) i j = G i j at hij
  rw [← hij, Matrix.mul_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro k _
  change ⟪B k i,B k j⟫ = _
  rw [Real.inner_apply, show B k i = B i k from by simpa using sym.apply i k]

omit [Fintype V] in
theorem sep_eq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : V → E} (h : ∀ i j, ⟪P i,P j⟫ = G i j) :
    separation V G = squared P := by
  funext i j
  rw [sep_apply,←h,←h,←h,squared,norm_sub_sq_real,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  ring

theorem sep_mem (h : G.PosSemidef) : separation V G ∈ edm V := by
  obtain ⟨P,hP⟩ := realize_psd h
  rw [sep_eq hP]
  exact Realizable.of P

/-- Centering can use any prescribed vector w with sum one. -/
def gramSet (w : V → ℝ) : Set (Matrix V V ℝ) :=
  {G | G.PosSemidef ∧ ∀ i, ∑ j, w j * G i j = 0}

theorem convex_gramSet (w : V → ℝ) : Convex ℝ (gramSet w) := by
  rintro G ⟨hG,g⟩ H ⟨hH,h⟩ a b ha hb _
  refine ⟨(hG.smul ha).add (hH.smul hb), ?_⟩
  intro i
  simp only [Matrix.add_apply, Matrix.smul_apply,smul_eq_mul,mul_add,
    mul_left_comm (w _) a,mul_left_comm (w _) b,Finset.sum_add_distrib,
    ←Finset.mul_sum,g,h,mul_zero,add_zero]

theorem sep_inj (hw : ∑ j, w j = 1) : InjOn (separation V) (gramSet w) := by
  rintro G ⟨_,g⟩ H ⟨_,h⟩ e
  let d := fun i => G i i - H i i
  have eq (i j : V) : d i + d j = 2 * (G i j - H i j) := by
    have q := congrFun (congrFun e i) j
    rw [sep_apply,sep_apply] at q
    unfold d
    linarith
  have avg (i : V) : d i + ∑ j, w j * d j = 0 := by
    calc
      _ = ∑ j, w j * (d i + d j) := by
        simp only [mul_add, Finset.sum_add_distrib, ←Finset.sum_mul, hw, one_mul]
      _ = ∑ j, 2 * (w j * G i j - w j * H i j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [eq]
        ring
      _ = 0 := by rw [← Finset.mul_sum, Finset.sum_sub_distrib, g,h,sub_self,mul_zero]
  have zero (i : V) : d i = 0 := by
    have z : ∑ j, w j * d j = d i := by
      calc
        _ = ∑ j, w j * d i := Finset.sum_congr rfl fun j _ =>
          congrArg (fun x => w j * x) (show d j = d i by linarith [avg i,avg j])
        _ = d i := by rw [←Finset.sum_mul,hw,one_mul]
    linarith [avg i]
  ext i j
  linarith [eq i j,zero i,zero j]

variable [Nonempty V]

def gramObjective (α : V → ℝ) := objective α ∘ separation V

theorem strict_gram (ha : ∀ i, 0 < α i) (hs : ∑ i, α i = 1) (hw : ∑ i, w i = 1) :
    StrictConcaveOn ℝ (gramSet w) (gramObjective α) := by
  refine ⟨convex_gramSet w, ?_⟩
  intro G hG H hH ne a b h₁ h₂ hab
  have unequal := fun q => ne (sep_inj hw hG hH q)
  have L := (strict_edm ha hs).2 (sep_mem hG.1) (sep_mem hH.1) unequal h₁ h₂ hab
  rw [← (separation V).map_smul, ← (separation V).map_smul, ← (separation V).map_add] at L
  exact L

#print axioms realize_psd
#print axioms sep_inj
#print axioms strict_gram
end WinterDistances
end
end

/- Source file Formal/Lean/WinterRays.lean -/
section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace WinterWinner
set_option maxHeartbeats 450000
variable {V W : Type} [Fintype V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable {α : V → ℝ} {r : V → W} {b : V → ℝ}

/- An unconditional strict-concavity theorem for every nonconstant
configuration, every number of labels, all prescribed positive masses,
and any two different scales of its Gram matrix, including zero. -/
theorem positive (ha : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    {i j : V} (neq : r i ≠ r j) : 0 < value α r := by
  obtain ⟨b,hb⟩ := minimum ha hs r
  let m := ∫ x, top r b x ∂stdGaussian W
  have nm (k) : 0 ≤ α k * (m-b k) := mul_nonneg (ha k).le (sub_nonneg.mpr (origin r b k))
  have eq : value α r = ∑ k, α k * (m-b k) := by
    have d : value α r = cost α r b := le_antisymm (below (fun k => (ha k).le) hs r b)
      (le_ciInf hb)
    rw [d]
    simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hs,one_mul]
    rfl
  rw [eq]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun k _ => nm k) ?_
  intro e
  have win (k : V) : ∀ᵐ x ∂stdGaussian W, top r b x = ⟪r k,x⟫ + b k := by
    have z := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => nm k)).mp e.symm k (Finset.mem_univ _)
    have w := (mul_eq_zero.mp z).resolve_left (ha k).ne'
    have h : (∫ x, top r b x - (⟪r k,x⟫ + b k) ∂stdGaussian W) = 0 := by
      rw [integral_sub (integrable _ _) (affine _ _),
        integrate (μ:=stdGaussian W) IsGaussian.integrable_id,integral_id_stdGaussian,
        inner_zero_right,zero_add,integral_const,probReal_univ,one_smul]
      exact w
    have l : 0 ≤ (fun x => top r b x - (⟪r k,x⟫ + b k)) :=
      fun x => sub_nonneg.mpr (Finset.le_sup' (fun k => ⟪r k,x⟫ + b k) (Finset.mem_univ _))
    exact ((integral_eq_zero_iff_of_nonneg l
      ((integrable r b).sub (affine _ _))).mp h).mono (fun _ hx => sub_eq_zero.mp hx)
  obtain ⟨x,hx,hy,hz⟩ := ((win i).and ((win j).and
    (hyperplane (sub_ne_zero.mpr neq) (b j - b i)))).exists
  rw [inner_sub_left] at hz
  exact hz (by linarith)

omit [BorelSpace W] in
theorem scale_cost (α : V → ℝ) (r : V → W) (b : V → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    cost α (a • r) (a • b) = a * cost α r b := by
  have h : top (a • r) (a • b) = fun x => a * top r b x := by
    funext x
    obtain ⟨i,hi,win⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => ⟪r i,x⟫ + b i)
    unfold top
    apply le_antisymm
    · apply Finset.sup'_le
      intro j hj
      simp only [Pi.smul_apply,real_inner_smul_left,smul_eq_mul,←mul_add]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j => ⟪r j,x⟫+b j) hj) ha
    · have h' := Finset.le_sup' (fun j => ⟪(a • r) j,x⟫+(a • b) j) hi
      rw [win]
      exact le_trans (le_of_eq (by simp [real_inner_smul_left,mul_add])) h'
  unfold cost
  rw [h,integral_const_mul,mul_sub,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_left_comm]

theorem scale (ha : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (r : V → W) {a : ℝ} (h : 0 ≤ a) :
    value α (a • r) = a * value α r := by
  have hb := below (W:=W) (fun k => (ha k).le) hs
  obtain ⟨b,m⟩ := minimum ha hs r
  apply le_antisymm
  · apply (hb (a • r) (a • b)).trans
    rw [scale_cost α r b h]
    exact mul_le_mul_of_nonneg_left (le_ciInf m) h
  · apply le_ciInf
    intro c
    rcases h.eq_or_lt with z|a0
    · subst a
      rw [zero_mul]
      exact lower (fun k => (ha k).le) hs _ _
    have w := scale_cost α r (a⁻¹ • c) h
    rw [smul_inv_smul₀ a0.ne'] at w
    rw [w]
    exact mul_le_mul_of_nonneg_left (hb _ _) h

theorem rays (ha : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    {i j : V} (neq : r i ≠ r j) :
    StrictConcaveOn ℝ (Ici 0) (fun u : ℝ => value α (Real.sqrt u • r)) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy d a b ap bp ab
  have h := Real.strictConcaveOn_sqrt.2 hx hy d ap bp ab
  simp only [smul_eq_mul] at h
  simp only [scale ha hs r (Real.sqrt_nonneg _),smul_eq_mul]
  have z := mul_lt_mul_of_pos_right h (positive ha hs neq)
  linarith

#print axioms positive
#print axioms scale_cost
#print axioms scale
#print axioms rays
end WinterWinner
end
end

/- Source file Formal/Lean/WinterSuper.lean -/
section

open Set WinterWinner
open scoped RealInnerProductSpace
noncomputable section
namespace WinterDistances
set_option maxHeartbeats 1300000
variable {V : Type} {D H : V → V → ℝ} {a : ℝ}

theorem scaled {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : V → E) (ha : 0 ≤ a) : a • squared P = squared (Real.sqrt a • P) := by
  funext i j
  simp only [squared,Pi.smul_apply,smul_eq_mul,←smul_sub,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs,Real.sq_sqrt ha]

theorem scaled_mem (hD : D ∈ edm V) (ha : 0 ≤ a) : a • D ∈ edm V := by
  cases hD with
  | of P =>
    rw [scaled P ha]
    exact Realizable.of _

theorem sum_mem (hD : D ∈ edm V) (hH : H ∈ edm V) : D + H ∈ edm V := by
  have K := (convex_edm V) hD hH (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have L := scaled_mem K (show (0:ℝ) ≤ 2 by norm_num)
  rw [smul_add,smul_smul,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num, one_smul,one_smul] at L
  exact L

variable [Fintype V] [Nonempty V] {α : V → ℝ}
variable (ha : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)

def power (α : V → ℝ) (D : V → V → ℝ) := (objective α D)^2

include ha hs

theorem objective_scale (hD : D ∈ edm V) (h : 0 ≤ a) :
    objective α (a • D) = Real.sqrt a * objective α D := by
  cases hD with
  | of P =>
    rw [scaled P h,realizes,realizes,scale ha hs P (Real.sqrt_nonneg _)]

theorem power_scale (hD : D ∈ edm V) (h : 0 ≤ a) :
    power α (a • D) = a * power α D := by
  rw [power,power,objective_scale ha hs hD h,mul_pow,Real.sq_sqrt h]

theorem objective_positive (hD : D ∈ edm V) (n : D ≠ 0) : 0 < objective α D := by
  cases hD with
  | of P =>
    have ex : ∃ i j, P i ≠ P j := by
      by_contra! h
      apply n
      funext i j
      simp [squared,h i j]
    obtain ⟨i,j,h⟩ := ex
    rw [realizes]
    exact positive ha hs h

theorem normalize_eq (hD : D ∈ edm V) (n : D ≠ 0) :
    objective α ((power α D)⁻¹ • D) = 1 := by
  have p := objective_positive ha hs hD n
  unfold power
  rw [objective_scale ha hs hD (by positivity),Real.sqrt_inv,Real.sqrt_sq p.le,
    inv_mul_cancel₀ p.ne']

theorem strict_super (hD : D ∈ edm V) (hH : H ∈ edm V) (d : D ≠ 0) (e : H ≠ 0)
    (ne : ¬∃ r : ℝ, 0 < r ∧ H = r • D) :
    power α D + power α H < power α (D + H) := by
  let A := power α D
  let B := power α H
  have ap : 0 < A := pow_pos (objective_positive ha hs hD d) _
  have bp : 0 < B := pow_pos (objective_positive ha hs hH e) _
  have mp : 0 < A+B := by positivity
  have distinct : A⁻¹ • D ≠ B⁻¹ • H := by
    intro eq
    apply ne
    refine ⟨B*A⁻¹,by positivity,?_⟩
    rw [←smul_smul,eq,smul_inv_smul₀ bp.ne']
  have L := (strict_edm ha hs).2 (scaled_mem hD (inv_nonneg.mpr ap.le))
    (scaled_mem hH (inv_nonneg.mpr bp.le)) distinct
    (show 0 < A/(A+B) by positivity) (show 0 < B/(A+B) by positivity)
    (by rw [←add_div,div_self mp.ne'])
  have combine : (A/(A+B)) • (A⁻¹ • D) + (B/(A+B)) • (B⁻¹ • H) = (A+B)⁻¹ • (D+H) := by
    rw [smul_smul,smul_smul,show A/(A+B)*A⁻¹ = (A+B)⁻¹ by field_simp,
      show B/(A+B)*B⁻¹ = (A+B)⁻¹ by field_simp,smul_add]
  rw [combine,normalize_eq ha hs hD d,normalize_eq ha hs hH e,smul_eq_mul,smul_eq_mul,
    mul_one,mul_one,←add_div,div_self mp.ne'] at L
  have K : 1 < power α ((A+B)⁻¹ • (D+H)) := by
    unfold power
    nlinarith
  rw [power_scale ha hs (sum_mem hD hH) (by positivity),← div_eq_inv_mul] at K
  exact (one_lt_div mp).mp K

#print axioms strict_super
end WinterDistances
end
end

/- Source file Formal/Lean/WinterPower.lean -/
section

open Set WinterWinner WithLp
open scoped RealInnerProductSpace
noncomputable section
namespace WinterDistances
set_option maxHeartbeats 1500000
variable {V : Type} [Fintype V] [Nonempty V] {α : V → ℝ} {D H : V → V → ℝ}
variable (ha : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
include ha hs

theorem power_zero : power α (0 : V → V → ℝ) = 0 := by
  have K : (0 : V → V → ℝ) ∈ edm V := by
    rw [show (0 : V → V → ℝ) = squared (fun _ : V => (0:ℝ)) from by funext i j; simp [squared]]
    exact Realizable.of _
  simpa using power_scale ha hs K (show (0:ℝ) ≤ 0 by rfl)

theorem power_eq (hD : D ∈ edm V) (hH : H ∈ edm V) :
    power α D + power α H = power α (D + H) ↔
      D = 0 ∨ H = 0 ∨ ∃ r : ℝ, 0 < r ∧ H = r • D := by
  constructor
  · intro h
    by_cases d : D = 0
    · exact Or.inl d
    by_cases e : H = 0
    · exact Or.inr (Or.inl e)
    refine Or.inr (Or.inr ?_)
    by_contra n
    exact (strict_super ha hs hD hH d e n).ne h
  · rintro (rfl|rfl|⟨r, hr, rfl⟩)
    · rw [power_zero ha hs, zero_add,zero_add]
    · rw [power_zero ha hs, add_zero,add_zero]
    · rw [show D + r • D = (1+r) • D by rw [add_smul,one_smul],
        power_scale ha hs hD hr.le, power_scale ha hs hD (by positivity)]
      ring

theorem superadditive (hD : D ∈ edm V) (hH : H ∈ edm V) :
    power α D + power α H ≤ power α (D + H) := by
  by_cases eq : D = 0 ∨ H = 0 ∨ ∃ r : ℝ, 0 < r ∧ H = r • D
  · exact ((power_eq ha hs hD hH).mpr eq).le
  exact (strict_super ha hs hD hH (fun h => eq (Or.inl h))
    (fun h => eq (Or.inr (Or.inl h))) (fun h => eq (Or.inr (Or.inr h)))).le

/-- Homogeneity of order one makes the square concave, with equality along rays. -/
theorem power_concave : ConcaveOn ℝ (edm V) (power α) := by
  refine ⟨convex_edm V, ?_⟩
  intro D hD H hH a b ap bp _
  have K := superadditive ha hs (scaled_mem hD ap) (scaled_mem hH bp)
  rw [power_scale ha hs hD ap,power_scale ha hs hH bp] at K
  exact K

theorem unique_edm {S : Set (V → V → ℝ)} (conv : Convex ℝ S) (sub : S ⊆ edm V)
    (hD : D ∈ S) (hH : H ∈ S)
    (d : IsMaxOn (objective α) S D) (e : IsMaxOn (objective α) S H) : D = H :=
  ((strict_edm ha hs).subset sub conv).eq_of_isMaxOn d e hD hH

theorem unique_gram {w : V → ℝ} (hw : ∑ i, w i = 1)
    {G K : Matrix V V ℝ} {S : Set (Matrix V V ℝ)} (conv : Convex ℝ S) (sub : S ⊆ gramSet w)
    (hG : G ∈ S) (hK : K ∈ S)
    (g : IsMaxOn (gramObjective α) S G) (k : IsMaxOn (gramObjective α) S K) : G = K :=
  ((strict_gram ha hs hw).subset sub conv).eq_of_isMaxOn g k hG hK

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

omit ha hs [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [Fintype V] [Nonempty V] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem prod_squared (P : V → E) (Q : V → F) :
    squared (fun i => toLp 2 (P i,Q i)) = squared P + squared Q := by
  funext i j
  simp [squared,prod_norm_sq_eq_of_L2]

/-- Sharp square inequality for arbitrary paired Gaussian sites. -/
theorem square_pair (P : V → E) (Q : V → F) :
    (value α P)^2 + (value α Q)^2 ≤ (value α (fun i => toLp 2 (P i,Q i)))^2 ∧
    ((value α P)^2 + (value α Q)^2 = (value α (fun i => toLp 2 (P i,Q i)))^2 ↔
      squared P = 0 ∨ squared Q = 0 ∨ ∃ r : ℝ, 0 < r ∧ squared Q = r • squared P) := by
  have p : squared P ∈ edm V := Realizable.of _
  have q : squared Q ∈ edm V := Realizable.of _
  have K := And.intro (superadditive ha hs p q) (power_eq ha hs p q)
  rw [←prod_squared] at K
  simpa only [power,realizes] using K

#print axioms power_concave
#print axioms square_pair
#print axioms unique_edm
#print axioms unique_gram
end WinterDistances
end
end

/- Source file Formal/Lean/WinterZeroMass.lean -/
section

open Set Filter Topology MeasureTheory ProbabilityTheory WinterWinner
open scoped RealInnerProductSpace
noncomputable section
namespace WinterDistances
set_option maxHeartbeats 1300000
variable {V E : Type} {α : V → ℝ}

abbrev Active (α : V → ℝ) := {i : V // 0 < α i}

def weights (α : V → ℝ) (i : Active α) := α i.val

theorem weights_pos (α : V → ℝ) (i : Active α) : 0 < weights α i := i.property

def cropped (α : V → ℝ) : (V → V → ℝ) →ₗ[ℝ] (Active α → Active α → ℝ) where
  toFun := fun D i j => D i.val j.val
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem cropped_mem {D : V → V → ℝ} (α : V → ℝ) (hD : D ∈ edm V) :
    cropped α D ∈ edm (Active α) := by
  cases hD with
  | of P => exact Realizable.of (P ∘ Subtype.val)

def lifted (α : V → ℝ) (b : Active α → ℝ) (n : ℕ) (i : V) :=
  if hi : 0 < α i then b ⟨i,hi⟩ else -(n : ℝ)

theorem lifted_active (α : V → ℝ) (b : Active α → ℝ) (n : ℕ) :
    lifted α b n ∘ Subtype.val = (b : Active α → ℝ) := by
  funext i
  simp [lifted,i.property]

variable [Fintype V]

theorem active_nonempty (ha : ∀ i, 0 ≤ α i) (hs : ∑ i, α i = 1) : Nonempty (Active α) := by
  by_contra h
  have z (i : V) : α i = 0 := le_antisymm
    (le_of_not_gt fun p => h ⟨⟨i,p⟩⟩) (ha i)
  simp [z] at hs

theorem active_sum (ha : ∀ i, 0 ≤ α i) (c : V → ℝ) :
    (∑ i, α i * c i) = ∑ i : Active α, weights α i * c i.val := by
  let act := fun i => 0 < α i
  have t := Fintype.sum_subtype_add_sum_subtype act (fun i => α i * c i)
  have z : (∑ i : {j // ¬ act j}, α i.val * c i.val) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have he := le_antisymm (le_of_not_gt i.property) (ha i.val)
    rw [he,zero_mul]
  rw [z,add_zero] at t
  exact t.symm

theorem active_one (ha : ∀ i, 0 ≤ α i) (hs : ∑ i, α i = 1) :
    ∑ i : Active α, weights α i = 1 := by
  simpa [hs] using (active_sum ha (fun _ => 1)).symm

variable [Nonempty V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nonempty (Active α)]

theorem active_bound (P : V → E) (b : V → ℝ) (x : E) :
    top (P ∘ (Subtype.val : Active α → V)) (b ∘ Subtype.val) x ≤ top P b x :=
  Finset.sup'_le _ _ (fun i _ =>
    Finset.le_sup' (fun j => ⟪P j,x⟫ + b j) (Finset.mem_univ i.val))

theorem lifted_bound (P : V → E) (b : Active α → ℝ) (x : E) (n : ℕ) :
    top (P ∘ Subtype.val) b x ≤ top P (lifted α b n) x ∧
    top P (lifted α b n) x ≤ top P (lifted α b 0) x := by
  have lo := active_bound (α:=α) P (lifted α b n) x
  rw [lifted_active] at lo
  refine ⟨lo, Finset.sup'_le _ _ fun i _ => ?_⟩
  apply le_trans _ (Finset.le_sup' (fun j => ⟪P j,x⟫ + lifted α b 0 j) (Finset.mem_univ i))
  refine add_le_add_right ?_ _
  by_cases hi : 0 < α i
  · simp [lifted,hi]
  · simp [lifted,hi]

theorem lifted_eventually (P : V → E) (b : Active α → ℝ) (x : E) :
    ∀ᶠ n in atTop, top P (lifted α b n) x = top (P ∘ Subtype.val) b x := by
  let y := top (P ∘ Subtype.val) b x
  have off : ∀ᶠ n : ℕ in atTop, ∀ i, ⟪P i,x⟫ - y ≤ (n:ℝ) :=
    eventually_all.mpr fun i => tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [off] with n hn
  refine le_antisymm (Finset.sup'_le _ _ ?_) (lifted_bound P b x n).1
  intro i _
  by_cases hi : 0 < α i
  · rw [lifted,dite_eq_left hi]
    exact Finset.le_sup' (fun j : Active α => ⟪P j.val,x⟫ + b j)
      (Finset.mem_univ ⟨i,hi⟩)
  · rw [lifted,dite_eq_right hi]
    change ⟪P i,x⟫ + -(n:ℝ) ≤ y
    linarith [hn i]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem lifted_limit (P : V → E) (b : Active α → ℝ) :
    Tendsto (fun n => ∫ x, top P (lifted α b n) x ∂stdGaussian E) atTop
      (𝓝 (∫ x, top (P ∘ Subtype.val) b x ∂stdGaussian E)) := by
  have dom := (WinterWinner.integrable (P ∘ Subtype.val) b).norm.add
    (WinterWinner.integrable P (lifted α b 0)).norm
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (WinterWinner.cont _ _).aestronglyMeasurable) dom (fun n => ?_) ?_
  · apply ae_of_all
    intro x
    obtain ⟨lo,hi⟩ := lifted_bound P b x n
    simp only [Pi.add_apply,Real.norm_eq_abs]
    apply abs_le.mpr
    constructor
    · linarith [neg_le_abs (top (P ∘ Subtype.val) b x),abs_nonneg (top P (lifted α b 0) x)]
    · linarith [le_abs_self (top P (lifted α b 0) x),abs_nonneg (top (P ∘ Subtype.val) b x)]
  · apply ae_of_all
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [lifted_eventually P b x] with n hn
    exact hn.symm

/-- Zero-weight sites disappear in the infimum. Attainment of that infimum on the
full label set is not assumed. -/
theorem value_active (ha : ∀ i, 0 ≤ α i) (hs : ∑ i, α i = 1) (P : V → E) :
    value α P = value (weights α) (P ∘ Subtype.val) := by
  apply le_antisymm
  · refine le_ciInf fun b => ?_
    refine ge_of_tendsto ((lifted_limit P b).sub_const (∑ i, weights α i * b i)) ?_
    filter_upwards with n
    have H := below ha hs P (lifted α b n)
    rw [cost,active_sum ha] at H
    have eq (i : Active α) : lifted α b n i.val = b i := congrFun (lifted_active α b n) i
    simpa only [eq] using H
  · refine le_ciInf fun b => ?_
    have K := below (fun i => (weights_pos α i).le) (active_one ha hs)
      (P ∘ Subtype.val) (b ∘ Subtype.val)
    rw [cost] at K
    rw [cost,active_sum ha]
    exact K.trans (sub_le_sub_right (integral_mono
      (WinterWinner.integrable _ _) (WinterWinner.integrable _ _) (active_bound P b)) _)

#print axioms value_active
end WinterDistances

namespace WinterDistances
set_option maxHeartbeats 1300000
variable {V : Type} [Fintype V] [Nonempty V] {α : V → ℝ} {D H : V → V → ℝ}
variable (ha : ∀ i, 0 ≤ α i) (hs : ∑ i, α i = 1)
include ha hs

theorem objective_active [Nonempty (Active α)] (hD : D ∈ edm V) :
    objective α D = objective (weights α) (cropped α D) := by
  cases hD with
  | of P =>
    change objective α (squared P) =
      objective (weights α) (squared (P ∘ Subtype.val))
    rw [realizes,realizes,value_active ha hs]

theorem power_active [Nonempty (Active α)] (hD : D ∈ edm V) :
    power α D = power (weights α) (cropped α D) := by
  rw [power,power,objective_active ha hs hD]

theorem concave_nonnegative : ConcaveOn ℝ (edm V) (objective α) := by
  let : Nonempty (Active α) := active_nonempty ha hs
  refine ⟨convex_edm V, ?_⟩
  intro D hD H hH a b ap bp ab
  rw [objective_active ha hs hD,objective_active ha hs hH,
    objective_active ha hs ((convex_edm V) hD hH ap bp ab),map_add,map_smul,map_smul]
  exact (strict_edm (weights_pos α) (active_one ha hs)).concaveOn.2
    (cropped_mem α hD) (cropped_mem α hH) ap bp ab

/-- Exact criterion for a strict chord inequality with zero masses allowed. -/
theorem strict_gap (hD : D ∈ edm V) (hH : H ∈ edm V)
    {a b : ℝ} (ap : 0 < a) (bp : 0 < b) (ab : a+b = 1) :
    a • objective α D + b • objective α H < objective α (a • D + b • H) ↔
      cropped α D ≠ cropped α H := by
  let : Nonempty (Active α) := active_nonempty ha hs
  rw [objective_active ha hs hD,objective_active ha hs hH,
    objective_active ha hs ((convex_edm V) hD hH ap.le bp.le ab),map_add,map_smul,map_smul]
  constructor
  · intro l e
    rw [e,← add_smul,ab,one_smul,← add_smul,ab,one_smul] at l
    exact (lt_irrefl _ l)
  · intro ne
    exact (strict_edm (weights_pos α) (active_one ha hs)).2
      (cropped_mem α hD) (cropped_mem α hH) ne ap bp ab

/-- If an inactive label exists, moving only that point gives a nontrivial
chord with zero gap. This constructs a counterexample on the full EDM cone. -/
theorem strict_iff_positive :
    StrictConcaveOn ℝ (edm V) (objective α) ↔ ∀ i, 0 < α i := by
  refine ⟨?_,fun h => strict_edm h hs⟩
  intro s k
  by_contra n
  classical
  let P := fun _ : V => (0 : ℝ)
  let Q := fun j : V => if j = k then (1:ℝ) else 0
  have Pm : squared P ∈ edm V := Realizable.of P
  have Qm : squared Q ∈ edm V := Realizable.of Q
  obtain ⟨i⟩ := active_nonempty ha hs
  have ne : squared P ≠ squared Q := by
    intro eq
    have e := congrFun (congrFun eq k) i.val
    have ik : i.val ≠ k := fun he => n (he ▸ i.property)
    simp [squared,P,Q,ik] at e
  have half : (0 : ℝ) < 1 / 2 := by norm_num
  have ab : (1:ℝ)/2 + 1/2 = 1 := by norm_num
  apply (strict_gap ha hs Pm Qm half half ab).mp (s.2 Pm Qm ne half half ab)
  funext j l
  have jk : j.val ≠ k := fun he => n (he ▸ j.property)
  have lk : l.val ≠ k := fun he => n (he ▸ l.property)
  change squared P j.val l.val = squared Q j.val l.val
  simp [squared,P,Q,jk,lk]

theorem power_concave_nonnegative : ConcaveOn ℝ (edm V) (power α) := by
  let : Nonempty (Active α) := active_nonempty ha hs
  refine ⟨convex_edm V, ?_⟩
  intro D hD H hH a b ap bp ab
  rw [power_active ha hs hD,power_active ha hs hH,
    power_active ha hs ((convex_edm V) hD hH ap bp ab),map_add,map_smul,map_smul]
  exact (power_concave (weights_pos α) (active_one ha hs)).2
    (cropped_mem α hD) (cropped_mem α hH) ap bp ab

theorem power_eq_active (hD : D ∈ edm V) (hH : H ∈ edm V) :
    power α D + power α H = power α (D + H) ↔ cropped α D = 0 ∨ cropped α H = 0 ∨
      ∃ r : ℝ, 0 < r ∧ cropped α H = r • cropped α D := by
  let : Nonempty (Active α) := active_nonempty ha hs
  rw [power_active ha hs hD,power_active ha hs hH,
    power_active ha hs (sum_mem hD hH),map_add]
  exact power_eq (weights_pos α) (active_one ha hs) (cropped_mem α hD) (cropped_mem α hH)

/-- Every maximizer on a convex feasible set has the same active submatrix. -/
theorem unique_active {S : Set (V → V → ℝ)} (conv : Convex ℝ S) (sub : S ⊆ edm V)
    (hD : D ∈ S) (hH : H ∈ S)
    (d : IsMaxOn (objective α) S D) (e : IsMaxOn (objective α) S H) :
    cropped α D = cropped α H := by
  by_contra ne
  have half : (0 : ℝ) < 1 / 2 := by norm_num
  have ab : (1:ℝ)/2 + 1/2 = 1 := by norm_num
  have strict := (strict_gap ha hs (sub hD) (sub hH) half half ab).mpr ne
  have eq : objective α H = objective α D := le_antisymm (d hH) (e hD)
  rw [eq,← add_smul,ab,one_smul] at strict
  exact strict.not_ge (d (conv hD hH half.le half.le ab))

#print axioms concave_nonnegative
#print axioms strict_gap
#print axioms strict_iff_positive
#print axioms power_concave_nonnegative
#print axioms power_eq_active
#print axioms unique_active
end WinterDistances
end
end

/- Source file Formal/Lean/WinterSingular.lean -/
section
open Set MeasureTheory ProbabilityTheory WinterWinner WinterFusion WinterEndpoint WinterVariation
open scoped RealInnerProductSpace
noncomputable section
open WinterBridge Filter Topology WinterDistances
namespace WinterSingular
set_option maxHeartbeats 1700000
variable {V E F : Type} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [FiniteDimensional ℝ F]
    {P : V → E} {Q : V → F} {α : V → ℝ}


/-- Both derivatives genuinely exist. The inequality is pointwise on the open chord. -/
def Down (f : ℝ → ℝ) (s : ℝ) : Prop :=
  DifferentiableAt ℝ f s ∧ DifferentiableAt ℝ (deriv f) s ∧ deriv (deriv f) s < 0

theorem down_local {f g : ℝ → ℝ} {s : ℝ} (eq : f =ᶠ[𝓝 s] g) (h : Down g s) :
    Down f s := by
  refine ⟨h.1.congr_of_eventuallyEq eq, h.2.1.congr_of_eventuallyEq eq.deriv, ?_⟩
  rw [eq.deriv.deriv_eq]
  exact h.2.2

theorem down_injective {R : V → E} (u : Blocks P R)
    (ha : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (inj : ∀ i j, P i = P j → R i = R j → i = j)
    (ne : (fun i j => ‖P i-P j‖^2) ≠ (fun i j => ‖R i-R j‖^2))
    {s : ℝ} (h : s ∈ Ioo (0:ℝ) 1) :
    Down (fun t => value α (lift P R t)) s := by
  classical
  have : Nontrivial E := by
    by_contra! hE
    exact ne (by rw [Subsingleton.elim P R])
  obtain ⟨b,p,e⟩ := path_exists u ha hs inj
  have all (t : ℝ) (ht : t ∈ I) : Nonempty (Chart p t E) := by
    obtain ⟨c,_⟩ := WinterBridge.interior p ht (volume_final _ _)
    exact ⟨c⟩
  obtain ⟨c,a⟩ := WinterBridge.interior p h (volume_final _ _)
  have change : d (lift P R) 0 ≠ d (lift P R) 1 := by
    rw [(test_endpoints P R).1,(test_endpoints P R).2]
    exact ne
  have j := junction u e h (local_of_volume a.physical h)
  refine ⟨(first c.z h).differentiableAt, ?_, curvature all c j h change⟩
  have E' : deriv (obj α (lift P R)) =ᶠ[𝓝 s] slope p := by
    filter_upwards [isOpen_Ioo.mem_nhds h] with z hz
    exact real_deriv all hz
  exact ((second c.z h).congr_of_eventuallyEq E').differentiableAt

/-- No injectivity of either endpoint or of the joint family is required. -/
theorem down_fused {R : V → E} (u : Blocks P R)
    (ha : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (ne : (fun i j => ‖P i-P j‖^2) ≠ (fun i j => ‖R i-R j‖^2))
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Down (fun s => value α (lift P R s)) t := by
  classical
  let A := Set.range (fun i => (P i,R i))
  let q : V → A := Set.rangeFactorization (fun i => (P i,R i))
  have hq : Function.Surjective q := Set.rangeFactorization_surjective
  let : Fintype A := Fintype.ofSurjective q hq
  let : Nonempty A := Nonempty.map q inferInstance
  let p : A → E := fun x => x.val.1
  let r : A → E := fun x => x.val.2
  have B : Blocks p r := {
    proj := u.proj
    left := by
      intro x
      obtain ⟨i,rfl⟩ := hq x
      exact u.left i
    right := by
      intro x
      obtain ⟨i,rfl⟩ := hq x
      exact u.right i
    orth := by
      intro x y
      obtain ⟨i,rfl⟩ := hq x
      obtain ⟨j,rfl⟩ := hq y
      exact u.orth i j }
  have inj : ∀ x y, p x = p y → r x = r y → x = y := by
    intro x y h₁ h₂
    exact Subtype.ext (Prod.ext h₁ h₂)
  have change : (fun i j => ‖p i-p j‖^2) ≠ (fun i j => ‖r i-r j‖^2) := by
    intro h
    apply ne
    funext i j
    exact congrFun (congrFun h (q i)) (q j)
  have eq : (fun s => value α (lift P R s)) =
      (fun s => value (grouped q α) (lift p r s)) := by
    funext s
    exact merged q α hq (fun i => (ha i).le) hs (lift p r s)
  rw [eq]
  exact down_injective B (grouped_pos q α hq ha) (group_one q α hs) inj change ht

/-- Two arbitrary finite families in possibly different Euclidean spaces. -/
theorem down_pair (ha : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (ne : (fun i j => ‖P i-P j‖^2) ≠ (fun i j => ‖Q i-Q j‖^2))
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Down
      (fun s => value α (lift (left F P) (right E Q) s)) t := by
  exact down_fused (both P Q) ha hs (by simpa only [left_dist, right_dist] using ne) ht

#print axioms down_fused
#print axioms down_pair


theorem edm_down {D H : V → V → ℝ} (ha : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (hD : D ∈ edm V) (hH : H ∈ edm V) (ne : D ≠ H) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Down (fun s => objective α ((1-s) • D + s • H)) t := by
  cases hD with
  | of P =>
    cases hH with
    | of Q =>
      refine down_local ?_ (down_pair (P:=P) (Q:=Q) ha hs ne ht)
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s h
      rw [mix P Q (sub_nonneg.mpr h.2.le) h.1.le (by ring), realizes]

theorem gram_down {w : V → ℝ} {G H : Matrix V V ℝ}
    (ha : ∀ i, 0 < α i) (hs : ∑ i, α i = 1) (hw : ∑ i, w i = 1)
    (hG : G ∈ gramSet w) (hH : H ∈ gramSet w) (ne : G ≠ H)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Down (fun s => gramObjective α ((1-s) • G + s • H)) t := by
  have change := fun e => ne (sep_inj hw hG hH e)
  simpa only [gramObjective,Function.comp_apply,map_add,map_smul] using
    edm_down ha hs (sep_mem hG.1) (sep_mem hH.1) change ht

#print axioms down_local
#print axioms down_injective
#print axioms edm_down
#print axioms gram_down

/-- Local comparison on the open segment, not a differentiation at its endpoints. -/
theorem on_support {D H : V → V → ℝ} (ha : ∀ i, 0 ≤ α i) (hs : ∑ i, α i = 1)
    (hD : D ∈ edm V) (hH : H ∈ edm V) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Down (fun s => objective α ((1-s) • D + s • H)) t ↔ cropped α D ≠ cropped α H := by
  let : Nonempty (Active α) := active_nonempty ha hs
  have E' : (fun s => objective α ((1-s) • D + s • H)) =ᶠ[𝓝 t]
      (fun s => objective (weights α) ((1-s) • cropped α D + s • cropped α H)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s h
    rw [objective_active ha hs ((convex_edm V) hD hH
      (sub_nonneg.mpr h.2.le) h.1.le (by ring)),map_add,map_smul,map_smul]
  constructor
  · intro hn e
    have q := (down_local E'.symm hn).2.2
    have const : (fun s : ℝ => objective (weights α) ((1-s) • cropped α D + s • cropped α H)) =
        fun _ => objective (weights α) (cropped α H) := by
      funext s
      rw [e, ←add_smul,sub_add_cancel,one_smul]
    rw [const] at q
    simp at q
  · intro ne
    exact down_local E' (edm_down (weights_pos α) (active_one ha hs)
      (cropped_mem α hD) (cropped_mem α hH) ne ht)

/-- Uncentred covariances must be compared through pair variances. -/
theorem covariance_iff {G H : Matrix V V ℝ} (ha : ∀ i, 0 ≤ α i) (hs : ∑ i, α i = 1)
    (hG : G.PosSemidef) (hH : H.PosSemidef)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Down (fun s => gramObjective α ((1-s) • G + s • H)) t ↔
      cropped α (separation V G) ≠ cropped α (separation V H) := by
  simpa only [gramObjective,Function.comp_apply,map_add,map_smul] using
    on_support ha hs (sep_mem hG) (sep_mem hH) ht

#print axioms on_support
#print axioms covariance_iff
end WinterSingular
end
end
