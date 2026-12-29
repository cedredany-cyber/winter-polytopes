module
/- Daniel Kanaan, Winter Lean supplement 1.0.0. Lean module port.
   Files grouped in sections. Imports and visibility adapted for Lean 4.36.0. -/
public import Formal.Group19
public import Formal.Group18
public import Formal.Group17

@[expose] public section

/- Source file Formal/Lean/WinterPhysicalCube.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterBridge WinterWedge WinterCurtain
  WinterTriangle WinterVolume WinterHilbert
open scoped RealInnerProductSpace
noncomputable section
open WinterIntegral
namespace WinterHilbert.Cube
open WinterBochner
set_option maxHeartbeats 1500000
variable {V W : Type} [Fintype V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable {E : Type} [Fintype E] (D : Cube V E W) (g f : V → W → ℝ)

omit [Nonempty V] [BorelSpace W] in
theorem average (F : V → V → W → ℝ) (s : ∀ i j x, F i j x = F j i x)
    (z : ∀ i x, F i i x = 0) :
    avg D.r D.b D.n D.t F = ∑ u, ∫ x, F (D.e u) (D.f u) x ∂D.μ u := by
  classical
  let L (i j) := ∫ x in box W D.t, F i j x ∂ν D.r D.b i j D.n
  have eq (i j) : L i j = L j i := by
    have swap : ν D.r D.b i j D.n = ν D.r D.b j i D.n := by
      unfold ν
      simp_rw [mul_comm (p D.r D.b D.n _ i) (p D.r D.b D.n _ j)]
    unfold L
    rw [swap,funext (s i j)]
  have dia (i) : L i i = 0 := by simp [L,z]
  have h := WinterEndpoint.ordered D.pairs L eq
  simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),dia,sub_zero] at h
  change (∑ i, ∑ j, L i j) / 2 = ∑ u, L (D.e u) (D.f u)
  rw [h];ring

variable {g f}
omit [MeasurableSpace W] [BorelSpace W] [Fintype E] in
lemma contRow (hg : ∀ i, ContDiff ℝ 2 (g i)) (i) :
    Continuous (fun x => rowT D.r D.b D.n g x i) :=
  continuous_finsetSum _ fun k _ => (p_smooth _ _ _ _).continuous.mul (co _ _ _ hg i k)

def projected (hg : ∀ i, ContDiff ℝ 2 (g i)) := D.fields (D.contRow hg)

theorem grad_avg (hg : ∀ i, ContDiff ℝ 1 (g i)) (hf : ∀ i, ContDiff ℝ 1 (f i)) :
    avg D.r D.b D.n D.t (testG g f) = ⟪D.gradient hg,D.gradient hf⟫ := by
  rw [D.average,gradient,gradient,fields_inner]
  · rfl
  · intro i j x
    unfold testG
    rw [←neg_sub (velocities g x j),←neg_sub (velocities f x j),inner_neg_neg]
  · intros; simp [testG]

theorem projected_green (hg : ∀ i, ContDiff ℝ 2 (g i)) (hf : ∀ i, ContDiff ℝ 1 (f i))
    (wall : ∀ i, Wall D.t (g i)) :
    ⟪D.projected hg,D.fields (fun i => (hf i).continuous)⟫ =
    ⟪D.gradient (fun i => (hg i).of_le (by norm_num)),D.gradient hf⟫ := by
  rw [←D.grad_avg,←green_avg D.r D.b D.n D.t g f hg hf wall,projected,fields_inner,D.average]
  · simp only [Real.inner_apply,testP,mul_comm]
  · intros;unfold testP;ring
  · intros;simp [testP]

theorem projected_sq (hg : ∀ i, ContDiff ℝ 2 (g i)) :
    avg D.r D.b D.n D.t (pairP D.r D.b D.n g) = ‖D.projected hg‖^2 := by
  rw [D.average,projected,fields_sq]
  · simp only [Real.norm_eq_abs,sq_abs,pairP]
  · intros;unfold pairP;ring
  · intros;simp [pairP]

theorem gradient_avg_sq (hg : ∀ i, ContDiff ℝ 1 (g i)) :
    avg D.r D.b D.n D.t (pairG g) = ‖D.gradient hg‖^2 := by
  rw [←real_inner_self_eq_norm_sq,←D.grad_avg]
  have eq : pairG g = testG g g := by funext i j x;simp [testG,pairG]
  rw [eq]

def physicalScalar (hg : ∀ i, ContDiff ℝ 3 (g i)) (wall : ∀ i, Wall D.t (g i)) :
    Scalar V W (‖D.gradient (fun i => (hg i).of_le (by norm_num))‖^2)
      (‖D.projected (fun i => (hg i).of_le (by norm_num))‖^2) := by
  rw [←D.projected_sq,←D.gradient_avg_sq]
  exact physical D.r D.b D.n D.t g hg wall

#print axioms average
#print axioms projected_green
#print axioms projected_sq
#print axioms gradient_avg_sq
#print axioms physicalScalar
end WinterHilbert.Cube
end
end

/- Source file Formal/Lean/WinterCubeDrift.lean -/
section
open Set Filter Topology MeasureTheory WinterBridge WinterStar WinterCurtain WinterTriangle
open WinterIntegral WinterBochner
open scoped RealInnerProductSpace
noncomputable section
namespace WinterHilbert.Cube
set_option maxHeartbeats 1650000
variable {V E W : Type} [Fintype V] [Nonempty V] [Fintype E]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    (D : Cube V E W)

def β (i j : V) (x : W) : W →L[ℝ] ℝ :=
  p D.r D.b D.n x j • fderiv ℝ (potential D.r D.b D.n i j) x

omit [Fintype E] [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W] in
theorem β_cont (i j : V) : Continuous (D.β i j) :=
  (p_smooth _ _ _ _).continuous.smul
    ((WinterIntegral.smooth D.r D.b D.n i j).continuous_fderiv (by norm_num))

omit [Fintype E] [MeasurableSpace W] [BorelSpace W] in
theorem row_identity (g : V → W → ℝ) (x : W) (i : V) :
    rowT D.r D.b D.n g x i = negLap (g i) x +
      (∑ j, D.β i j x (nabla (g i) x - nabla (g j) x)) -
      ∑ j, p D.r D.b D.n x j * negLap (g j) x := by
  simp only [rowT,mean,operator,laps,velocities,β,smul_apply,smul_eq_mul,
    mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ←Finset.sum_mul,sum_p,one_mul]
  change negLap (g i) x - _ + _ = _
  rw [sub_add_eq_add_sub]
  rfl

/- On physical fields the bounded map B is the exact remainder after
subtracting the scalar negative Laplacian. The weighted mean of the
Laplacians is a common function of x and disappears in differences. -/
omit [Fintype E] in
theorem projected_split {g : V → W → ℝ} (hg : ∀ i, ContDiff ℝ 2 (g i)) :
    D.projected hg = D.fields (fun i => negLap_cont (hg i)) +
      D.B D.β_cont (D.gradient (fun i => (hg i).of_le (by norm_num))) := by
  let k := fun i => nabla_cont ((hg i).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2))
  let h := fun i => negLap_cont (hg i)
  change D.fields (D.contRow hg) = D.fields h + D.B D.β_cont (D.fields k)
  rw [B_fields]
  apply Subtype.ext
  apply WithLp.ofLp_injective
  funext u
  apply Lp.ext
  refine (D.fields_ae (D.contRow hg) u).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_add ((D.fields h).val u)
    ((D.fields (row_cont D.β_cont k)).val u)).symm
  filter_upwards [D.fields_ae h u, D.fields_ae (row_cont D.β_cont k) u] with x h1 h2
  rw [Pi.add_apply,h1,h2,D.row_identity,D.row_identity]
  ring

#print axioms β_cont
#print axioms row_identity
#print axioms projected_split
end WinterHilbert.Cube
end
end

/- Source file Formal/Lean/WinterInputModes.lean -/
section
open MeasureTheory Submodule Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace WinterVolume
variable {D H G U V ι C : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Ordinary orthonormal systems e (scalar modes) and v (normalised
gradients), excluding constant modes. X and Y change between ordinary and
weighted spaces. The finite formula is only required on the test domain.
In the Neumann application a i equals the inverse square root of the
positive eigenvalue. No completeness of the gradient system is required. -/
structure InputModes (L : D → H) (grad : D → G) (U V ι : Type)
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  X : H →L[ℝ] U
  Y : V →L[ℝ] G
  e : ι → U
  v : ι → V
  a : ι → ℝ
  inOrtho : Orthonormal ℝ e
  outOrtho : Orthonormal ℝ v
  decay : ∀ t : ℝ, 0 < t → ∃ s : Finset ι, ∀ i ∉ s, |a i| ≤ t
  finite : ∀ u, ∃ s : Finset ι, ∀ t : Finset ι, s ⊆ t →
    grad u = Y (∑ i ∈ t, (a i * ⟪e i, X (L u)⟫) • v i)

namespace InputModes
variable {L : D → H} {grad : D → G}

def read (A : InputModes L grad U V ι) (s : Finset ι) :
    H →L[ℝ] (↥s → ℝ) :=
  ContinuousLinearMap.pi (fun i => (innerSL ℝ (A.e i.val)).comp A.X)

def put (A : InputModes L grad U V ι) (s : Finset ι) :
    (↥s → ℝ) →L[ℝ] G :=
  A.Y.comp (∑ i : ↥s, ((ContinuousLinearMap.proj i : (↥s → ℝ) →L[ℝ] ℝ).smulRight
    (A.a i.val • A.v i.val)))

theorem read_put (A : InputModes L grad U V ι) (s : Finset ι) (y : H) :
    A.put s (A.read s y) =
      A.Y (∑ i ∈ s, (A.a i * ⟪A.e i, A.X y⟫) • A.v i) := by
  rw [put,ContinuousLinearMap.comp_apply,sum_apply]
  congr 1
  rw [Finset.sum_subtype s (p := fun i => i ∈ s) (fun i => Iff.rfl)]
  refine Finset.sum_congr rfl ?_
  intro i _
  change ⟪A.e i.val,A.X y⟫ • A.a i.val • A.v i.val = _
  rw [smul_smul,mul_comm]
#print axioms read_put

theorem finite_tail (A : InputModes L grad U V ι) (z : U) (t : Finset ι)
    {δ : ℝ} (p : 0 ≤ δ) (cut : ∀ i ∈ t, |A.a i| ≤ δ) :
    ‖∑ i ∈ t, (A.a i * ⟪A.e i,z⟫) • A.v i‖ ≤ δ * ‖z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg p (norm_nonneg _))).mp ?_
  rw [← real_inner_self_eq_norm_sq,A.outOrtho.inner_sum,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (A.inOrtho.sum_inner_products_le (s:=t) z) (sq_nonneg δ))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i hi
  simp only [starRingEnd_apply, star_trivial, Real.norm_eq_abs, sq_abs]
  have aa := (sq_le_sq₀ (abs_nonneg _) p).mpr (cut i hi)
  rw [sq_abs] at aa
  nlinarith only [mul_le_mul_of_nonneg_right aa (sq_nonneg ⟪A.e i,z⟫)]
#print axioms finite_tail

theorem error (A : InputModes L grad U V ι) (s : Finset ι)
    {δ : ℝ} (p : 0 ≤ δ) (cut : ∀ i ∉ s, |A.a i| ≤ δ) (u : D) :
    ‖grad u - A.put s (A.read s (L u))‖ ≤ (‖A.Y‖ * δ * ‖A.X‖) * ‖L u‖ := by
  classical
  obtain ⟨t,ht⟩ := A.finite u
  rw [ht (t ∪ s) Finset.subset_union_left,read_put,← map_sub,
    ← Finset.sum_sdiff (show s ⊆ t ∪ s from Finset.subset_union_right),add_sub_cancel_right]
  refine (A.Y.le_opNorm _).trans ?_
  rw [mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (A.finite_tail _ _ p (fun i hi => cut i (Finset.mem_sdiff.mp hi).2)).trans ?_
  exact mul_le_mul_of_nonneg_left (A.X.le_opNorm _) p
#print axioms error

/-- Explicit sufficient threshold for the reciprocal frequencies. -/
def cutoff (A : InputModes L grad U V ι) (B : G →L[ℝ] H) :=
  (3 * ‖B‖ * (1 + ‖B‖) * ‖A.Y‖ * ‖A.X‖ + 1)⁻¹

theorem cutoff_pos (A : InputModes L grad U V ι) (B : G →L[ℝ] H) :
    0 < A.cutoff B := by unfold cutoff; positivity

theorem cutoff_small (A : InputModes L grad U V ι) (B : G →L[ℝ] H) :
    3 * (‖B‖ * (‖A.Y‖ * A.cutoff B * ‖A.X‖)) * (1 + ‖B‖) ≤ 1 := by
  let m := 3 * ‖B‖ * (1 + ‖B‖) * ‖A.Y‖ * ‖A.X‖
  have pm : 0 < m + 1 := by unfold m; positivity
  calc
    _ = m * (m + 1)⁻¹ := by unfold m cutoff; ring
    _ ≤ (m + 1) * (m + 1)⁻¹ := mul_le_mul_of_nonneg_right
      (by linarith) (inv_nonneg.mpr pm.le)
    _ = 1 := mul_inv_cancel₀ pm.ne'

variable [AddCommGroup C] [Module ℝ C]
/-- Turn ordinary modes into a finite-cut certificate for the
weighted operator, without assuming stability or any approximation
property of the projected weighted equation. -/
def toCut (A : InputModes L grad U V ι) {T : D → H} {K : C →ₗ[ℝ] H}
    [FiniteDimensional ℝ K.range] (B : G →L[ℝ] H) (mean : D → C)
    (dense : DenseRange L)
    (constants : ∀ c u, ⟪K c,T u⟫ = 0)
    (split : ∀ u, T u + K (mean u) = L u + B (grad u)) :
    DriftCut T K grad := by
  let s := (A.decay _ (A.cutoff_pos B)).choose
  exact {
    L := L, mean := mean, B := B, F := ↥s → ℝ
    P := A.read s, E := A.put s, dense := dense
    constants := constants, split := split
    ε := ‖A.Y‖ * A.cutoff B * ‖A.X‖
    small := A.cutoff_small B
    low := A.error s (A.cutoff_pos B).le (A.decay _ (A.cutoff_pos B)).choose_spec }
#print axioms cutoff_small
#print axioms toCut
end InputModes
end WinterVolume
end
end

/- Source file Formal/Lean/WinterNeumann.lean -/
section

/-!
Test polynomials specified by their *Laplacian* coefficients. Green
and orthogonality to constants need be checked just on single modes.
All finite cut data, the dense reference range, and the extension
to every polynomial are constructed here.
-/
open MeasureTheory Submodule Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace WinterVolume
variable {H G U V ι C : Type}
  [AddCommGroup C] [Module ℝ C]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- e is the scalar system in H and X e is orthonormal in U.
v is the normalised unweighted gradient system. The unrestricted
constant coefficient c is invisible to T and grad. -/
structure Neumann (K : C →ₗ[ℝ] H) (G U V ι : Type)
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  X : H →L[ℝ] U
  Y : V →L[ℝ] G
  B : G →L[ℝ] H
  e : ι → H
  v : ι → V
  a : ι → ℝ
  inOrtho : Orthonormal ℝ (fun i => X (e i))
  outOrtho : Orthonormal ℝ v
  zeroMode : ∀ i c, ⟪X (e i), X (K c)⟫ = 0
  total : Dense (↑(Submodule.span ℝ (Set.range K ∪ Set.range e)) : Set H)
  decay : ∀ t : ℝ, 0 < t → ∃ s : Finset ι, ∀ i ∉ s, |a i| ≤ t

namespace Neumann
variable {K : C →ₗ[ℝ] H}
abbrev Poly (C ι : Type) := C × (ι →₀ ℝ)
def slope (b : Neumann K G U V ι) (i : ι) := b.Y (b.a i • b.v i)
def column (b : Neumann K G U V ι) (i : ι) := b.e i + b.B (b.slope i)
def grad (b : Neumann K G U V ι) : Poly C ι →ₗ[ℝ] G :=
  (Finsupp.linearCombination ℝ b.slope).comp (LinearMap.snd ℝ _ _)
def T (b : Neumann K G U V ι) : Poly C ι →ₗ[ℝ] H :=
  (Finsupp.linearCombination ℝ b.column).comp (LinearMap.snd ℝ _ _)
def L (b : Neumann K G U V ι) : Poly C ι →ₗ[ℝ] H :=
  K.comp (LinearMap.fst ℝ _ _) +
    (Finsupp.linearCombination ℝ b.e).comp (LinearMap.snd ℝ _ _)

variable (b : Neumann K G U V ι)
theorem dense : DenseRange b.L := by
  have h : Submodule.span ℝ (Set.range K ∪ Set.range b.e) ≤ b.L.range := by
    refine Submodule.span_le.mpr ?_
    rintro y (⟨c,rfl⟩|⟨i,rfl⟩)
    · exact ⟨(c,0),by simp [L]⟩
    · exact ⟨(0,Finsupp.single i 1),by simp [L]⟩
  exact b.total.mono (show (↑(Submodule.span ℝ (Set.range K ∪ Set.range b.e)) : Set H)
    ⊆ Set.range b.L from h)
#print axioms dense

theorem split (x : Poly C ι) : b.T x + K x.1 = b.L x + b.B (b.grad x) := by
  rcases x with ⟨c,l⟩
  simp only [T,grad,L,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.snd_apply,
    LinearMap.fst_apply,Finsupp.linearCombination_apply,Finsupp.sum,column,
    smul_add,Finset.sum_add_distrib,map_sum,map_smul]
  abel
#print axioms split

theorem coefficient (x : Poly C ι) (i : ι) :
    ⟪b.X (b.e i), b.X (b.L x)⟫ = x.2 i := by
  have eq : b.X (Finsupp.linearCombination ℝ b.e x.2) =
      Finsupp.linearCombination ℝ (fun j => b.X (b.e j)) x.2 := by
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
  change ⟪_, b.X (K x.1 + (Finsupp.linearCombination ℝ b.e) x.2)⟫ = _
  rw [map_add,inner_add_right,b.zeroMode,zero_add,eq]
  exact b.inOrtho.inner_right_finsupp x.2 i
#print axioms coefficient

def modes : InputModes b.L b.grad U V ι where
  X := b.X
  Y := b.Y
  e i := b.X (b.e i)
  v := b.v
  a := b.a
  inOrtho := b.inOrtho
  outOrtho := b.outOrtho
  decay := b.decay
  finite := by
    intro x
    refine ⟨x.2.support, ?_⟩
    intro t ht
    change Finsupp.linearCombination ℝ b.slope x.2 = _
    rw [Finsupp.linearCombination_apply,x.2.sum_of_support_subset ht _
      (by intros; simp),map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [b.coefficient,slope,← map_smul,smul_smul,mul_comm]
#print axioms modes

theorem constants (orth : ∀ c i, ⟪K c,b.column i⟫ = 0) (c : C) (x : Poly C ι) :
    ⟪K c,b.T x⟫ = 0 := by
  change ⟪_, Finsupp.linearCombination ℝ b.column x.2⟫ = _
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,inner_sum,
    real_inner_smul_right,orth,mul_zero,Finset.sum_const_zero]

theorem green (f : H) (g : G) (identity : ∀ i, ⟪f,b.column i⟫ = ⟪g,b.slope i⟫)
    (x : Poly C ι) : ⟪f,b.T x⟫ = ⟪g,b.grad x⟫ := by
  simp only [T,grad,LinearMap.comp_apply,Finsupp.linearCombination_apply,
    Finsupp.sum,inner_sum,real_inner_smul_right,identity]
#print axioms constants
#print axioms green

variable [FiniteDimensional ℝ C]
def cut (orth : ∀ c i, ⟪K c,b.column i⟫ = 0) : DriftCut b.T K b.grad :=
  b.modes.toCut b.B Prod.fst b.dense (b.constants orth) b.split
#print axioms cut

variable {J Ω : Type} [Fintype J] [MeasurableSpace Ω] [CompleteSpace H]
/-- The measured cube inputs after fixing the unweighted systems.
The scalar Bochner identities remain an analytic obligation. -/
def core {cost : C → ℝ} {energy : ℝ}
    (orth : ∀ c i, ⟪K c,b.column i⟫ = 0)
    (f : H) (g : G)
    (identity : ∀ i, ⟪f,b.column i⟫ = ⟪g,b.slope i⟫)
    (scalar : ∀ u : Poly C ι, Scalar J Ω (‖b.grad u‖^2) (‖b.T u‖^2))
    (target : ∀ c, cost c = ‖f + K c‖^2)
    (gradient : energy = ‖g‖^2) : CutCore J Ω C cost energy where
  D := Poly C ι
  H := H
  G := G
  T := b.T
  K := K
  grad := b.grad
  f := f
  g := g
  scalar := scalar
  green := b.green f g identity
  cut := b.cut orth
  target := target
  gradient := gradient
#print axioms core
end Neumann
end WinterVolume
end
end

/- Source file Formal/Lean/WinterRepresented.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterBridge WinterWedge WinterCurtain
  WinterTriangle WinterVolume WinterHilbert
open scoped RealInnerProductSpace
noncomputable section
open WinterIntegral
namespace WinterHilbert.Cube
open WinterBochner
set_option maxHeartbeats 1500000
variable {V W : Type} [Fintype V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable {E : Type} [Fintype E] (D : Cube V E W) (g f : V → W → ℝ)

open WinterStar WinterVariation Neumann
variable {ι : Type} {g f}
  (S : Neumann D.K (D.H W) (D.U ℝ) (D.U W) ι)

def Realised : Prop := ∀ u : Neumann.Poly (V → ℝ) ι, ∃ (g : V → W → ℝ)
  (hg : ∀ i, ContDiff ℝ 3 (g i)), (∀ i, Wall D.t (g i)) ∧
   S.grad u = D.gradient (fun i => (hg i).of_le (by norm_num)) ∧
   S.T u = D.projected (fun i => (hg i).of_le (by norm_num))

theorem green_columns (rep : D.Realised S) (hf : ∀ i, ContDiff ℝ 1 (f i)) (j : ι) :
    ⟪D.fields (fun i => (hf i).continuous), S.column j⟫ =
    ⟪D.gradient hf,S.slope j⟫ := by
  classical
  obtain ⟨g,hg,hw,G,L⟩ := rep (0,Finsupp.single j 1)
  simp only [Neumann.grad,Neumann.T,LinearMap.comp_apply,LinearMap.snd_apply,
    Finsupp.linearCombination_single,one_smul] at G L
  rw [G,L,real_inner_comm,D.projected_green _ hf hw,real_inner_comm]

theorem const_grad (c : V → ℝ) :
    D.gradient (U := fun i _ => c i) (fun _ => contDiff_const) = 0 := by
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [gradient,fields_sq]
  simp [nabla]

theorem orth_columns (rep : D.Realised S) (c : V → ℝ) (j : ι) :
    ⟪D.K c, S.column j⟫ = 0 := by
  rw [D.K_eq]
  have h := D.green_columns S rep (f := fun i _ => c i) (fun _ => contDiff_const) j
  rw [h,D.const_grad,inner_zero_left]

def scalar_solution (rep : D.Realised S) (u : Neumann.Poly (V → ℝ) ι) :
    Scalar V W (‖S.grad u‖^2) (‖S.T u‖^2) := by
  apply Classical.choice
  obtain ⟨g,hg,hw,G,L⟩ := rep u
  rw [G,L]
  exact ⟨D.physicalScalar hg hw⟩

def certificate (rep : D.Realised S) (hf : ∀ i, ContDiff ℝ 1 (f i)) :
    CutCore V W (V → ℝ)
     (fun c => ∑ u, ∫ x in box W D.t,
       (f (D.e u) x - f (D.f u) x + edge D.e D.f c u)^2 ∂ν D.r D.b (D.e u) (D.f u) D.n)
     (∑ u, ∫ x in box W D.t, WinterInterface.energy
       (fun y => f (D.e u) y - f (D.f u) y) x ∂ν D.r D.b (D.e u) (D.f u) D.n) :=
  S.core (D.orth_columns S rep) _ _ (D.green_columns S rep hf) (D.scalar_solution S rep)
    (D.target (fun i => (hf i).continuous)) (D.gradient_sq hf)

#print axioms green_columns
#print axioms orth_columns
#print axioms scalar_solution
#print axioms certificate
end WinterHilbert.Cube
end
end

/- Source file Formal/Lean/WinterLabels.lean -/
section
open Set Filter Topology MeasureTheory WinterBridge WinterStar Submodule WinterVariation
open scoped RealInnerProductSpace
noncomputable section
namespace WinterHilbert
set_option maxHeartbeats 1300000

abbrev Label (V : Type) [Fintype V] :=
  ↥((ℝ ∙ (WithLp.toLp 2 (fun _ : V => (1:ℝ)) : EuclideanSpace ℝ V))ᗮ)

abbrev J (V : Type) [Fintype V] := Fin (Module.finrank ℝ (Label V))

variable {V E : Type} [Fintype V] [Fintype E] {e f : E → V}

def basis (V : Type) [Fintype V] : OrthonormalBasis (J V) ℝ (Label V) :=
  stdOrthonormalBasis ℝ (Label V)

def coeff (j : J V) (i : V) := ((basis V j).val i) / Real.sqrt (Fintype.card V)

theorem centered (y : EuclideanSpace ℝ V) :
    y ∈ (ℝ ∙ (WithLp.toLp 2 (fun _ : V => (1:ℝ)) : EuclideanSpace ℝ V))ᗮ ↔
      ∑ i, y i = 0 := by
  rw [mem_orthogonal_singleton_iff_inner_left,PiLp.inner_apply]
  simp

theorem coeff_sum (j : J V) : ∑ i, coeff j i = 0 := by
  unfold coeff
  rw [←Finset.sum_div, (centered _).mp (basis V j).property,zero_div]

theorem edge_inner (h : Edges e f) (x y : V → ℝ) :
    (∑ u, edge e f x u * edge e f y u) =
      (Fintype.card V : ℝ) * (∑ i, x i * y i) - (∑ i, x i) * (∑ j, y j) := by
  classical
  let G (i j : V) := (x i - x j) * (y i - y j)
  have sym : ∀ i j, G i j = G j i := by intros; unfold G;ring
  have H := WinterEndpoint.ordered h G sym
  have row (i : V) : (∑ j ∈ Finset.univ.erase i, G i j) =
      (Fintype.card V : ℝ) * (x i*y i) - x i*(∑ j, y j) - (∑ j, x j)*y i + ∑ j, x j*y j := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),show G i i = 0 by simp [G],sub_zero]
    have w (j) : G i j = x i*y i - x i*y j - x j*y i + x j*y j := by unfold G;ring
    simp only [w,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum,←Finset.sum_mul]
  simp only [row,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum,←Finset.sum_mul] at H
  change (∑ u, G (e u) (f u)) = _
  linarith

variable [Nonempty V]

theorem coeff_ortho (h : Edges e f) (j k : J V) :
    (∑ u, edge e f (coeff j) u * edge e f (coeff k) u) = if j = k then 1 else 0 := by
  rw [edge_inner h,coeff_sum,zero_mul,sub_zero]
  have dot := (basis V).inner_eq_ite j k
  rw [Submodule.coe_inner,PiLp.inner_apply] at dot
  simp only [Real.inner_apply] at dot
  have pos : 0 < (Fintype.card V : ℝ) := by positivity
  simp only [coeff,div_mul_div_comm,Real.mul_self_sqrt pos.le,←Finset.sum_div]
  rw [mul_div_cancel₀ _ pos.ne']
  exact dot

theorem decompose (x : V → ℝ) :
    ∃ (m : ℝ) (a : J V → ℝ), ∀ i, ∑ j, a j * coeff j i = x i - m := by
  let N := (Fintype.card V : ℝ)
  have pos : 0 < N := by unfold N; positivity
  let m := (∑ i, x i) / N
  let z : EuclideanSpace ℝ V := WithLp.toLp 2 (fun i => x i - m)
  have hz : ∑ i, z i = 0 := by
    change ∑ i, (x i - m) = 0
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ pos.ne').symm
  let y : Label V := ⟨z,(centered _).mpr hz⟩
  let a := (basis V).repr y
  refine ⟨m,fun j => Real.sqrt N * a j, fun i => ?_⟩
  let p : Label V →ₗ[ℝ] ℝ := {
    toFun := fun q => q.val i
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have eq := congrArg p ((basis V).sum_repr y)
  rw [map_sum] at eq
  change (∑ j, p (a j • basis V j)) = x i - m at eq
  rw [←eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  change Real.sqrt N * a j * ((basis V j).val i / Real.sqrt N) = a j * (basis V j).val i
  field_simp

#print axioms edge_inner
#print axioms coeff_ortho
#print axioms decompose
end WinterHilbert
end
end

/- Source file Formal/Lean/WinterFrequencies.lean -/
section
/-!
Neumann frequencies for a cube of side length 2 R, including any
finite multiplicity of the scalar system. Ordinary Green on two modes
implies orthonormality of the normalised gradients.
-/
open MeasureTheory Submodule Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace WinterVolume.Frequencies

abbrev Index (J A : Type) := {i : J × (A → ℕ) // i.2 ≠ 0}

variable {J A : Type} [Fintype A]
def size (k : Index J A) := Real.sqrt (∑ j, (k.val.2 j : ℝ)^2)
def multiplier (R : ℝ) (k : Index J A) := (2 * R / Real.pi) / size k
def eigen (R : ℝ) (k : Index J A) := (Real.pi / (2 * R))^2 * ∑ j, (k.val.2 j : ℝ)^2

theorem coord (k : Index J A) (j : A) : (k.val.2 j : ℝ) ≤ size k :=
  Real.le_sqrt_of_sq_le (Finset.single_le_sum (f:=fun i => (k.val.2 i : ℝ)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j))

theorem size_pos (k : Index J A) : 0 < size k := by
  by_contra! h
  apply k.property
  funext j
  have hh : (k.val.2 j : ℝ) ≤ 0 := (coord k j).trans h
  exact Nat.eq_zero_of_le_zero (by exact_mod_cast hh)

theorem normalise {R : ℝ} (p : 0 < R) (k : Index J A) :
    multiplier R k ^ 2 * eigen R k = 1 := by
  have hs := size_pos k
  have sq : size k ^ 2 = ∑ j, (k.val.2 j : ℝ)^2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  unfold eigen multiplier
  rw [← sq]
  field_simp [Real.pi_ne_zero]
#print axioms coord
#print axioms size_pos
#print axioms normalise

theorem decay [Finite J] {R : ℝ} (p : 0 < R) (t : ℝ) (tp : 0 < t) :
    ∃ s : Finset (Index J A), ∀ k ∉ s, |multiplier R k| ≤ t := by
  classical
  obtain ⟨m,hm⟩ := exists_nat_gt ((2 * R / Real.pi) / t)
  let lim := fun f : A → Fin (m+1) => fun j => (f j).val
  have hf : {k : Index J A | k.val.2 ∈ Set.range lim}.Finite :=
    Set.Finite.subset ((Set.finite_univ (α:=J)).prod
      (Set.finite_range lim) |>.preimage ((Subtype.val_injective
        (p:=fun i : J × (A → ℕ) => i.2 ≠ 0)).injOn)) (fun _ hx => ⟨Set.mem_univ _,hx⟩)
  refine ⟨hf.toFinset, ?_⟩
  intro k hk
  have ks : (m:ℝ) < size k := by
    by_contra! bad
    apply hk
    refine hf.mem_toFinset.mpr ?_
    have h (j : A) : k.val.2 j ≤ m := by exact_mod_cast (coord k j).trans bad
    exact ⟨fun j => ⟨k.val.2 j,Nat.lt_succ_of_le (h j)⟩, rfl⟩
  have l := size_pos k
  unfold multiplier
  rw [abs_of_pos (by positivity)]
  exact (div_le_iff₀ l).mpr (by
    rw [mul_comm t]
    exact (div_lt_iff₀ tp).mp (hm.trans ks) |>.le)
#print axioms decay

variable {U V G H C : Type}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem gradients {R : ℝ} (p : 0 < R) {e : Index J A → U} (base : Orthonormal ℝ e)
    (d : Index J A → V)
    (green : ∀ i j, ⟪d i,d j⟫ = eigen R j * ⟪e i,e j⟫) :
    Orthonormal ℝ (fun i => multiplier R i • d i) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [real_inner_smul_left,real_inner_smul_right,green,orthonormal_iff_ite.mp base]
  by_cases h : i = j
  · subst j
    simp only [ite_true, mul_one]
    rw [← mul_assoc,← pow_two,normalise p]
  · simp [h]
#print axioms gradients

variable [AddCommGroup C] [Module ℝ C]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
def ofCube [Finite J] {R : ℝ} (p : 0 < R) (K : C →ₗ[ℝ] H)
    (X : H →L[ℝ] U) (Y : V →L[ℝ] G) (B : G →L[ℝ] H)
    (e : Index J A → H) (d : Index J A → V)
    (base : Orthonormal ℝ (fun i => X (e i)))
    (green : ∀ i j, ⟪d i,d j⟫ = eigen R j * ⟪X (e i),X (e j)⟫)
    (mean : ∀ i c, ⟪X (e i), X (K c)⟫ = 0)
    (total : Dense (↑(Submodule.span ℝ (Set.range K ∪ Set.range e)) : Set H)) :
    Neumann K G U V (Index J A) where
  X := X
  Y := Y
  B := B
  e := e
  v i := multiplier R i • d i
  a := multiplier R
  inOrtho := base
  outOrtho := gradients p base d green
  zeroMode := mean
  total := total
  decay := decay p
#print axioms ofCube
end WinterVolume.Frequencies
end
end

/- Source file Formal/Lean/WinterTensor.lean -/
section
open Set Filter Topology MeasureTheory WinterBridge WinterStar WinterVariation WinterVolume.Frequencies
open scoped RealInnerProductSpace
noncomputable section
namespace WinterHilbert.Cube
set_option maxHeartbeats 1650000
variable {V E W F : Type} [Fintype V] [Nonempty V] [Fintype E]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : Cube V E W)

def tensor (j : J V) : D.Z F →ₗ[ℝ] D.H F :=
  (D.pack F).toLinearMap.comp (LinearMap.pi fun i => coeff j i • LinearMap.id)

theorem tensor_inner (j k : J V) (x y : D.Z F) :
    ⟪D.X F (D.tensor j x),D.X F (D.tensor k y)⟫ =
      (if j = k then 1 else 0 : ℝ) * ⟪x,y⟫ := by
  change ⟪D.X F (D.pack F (fun i => coeff j i • x)),
    D.X F (D.pack F (fun i => coeff k i • y))⟫ = _
  rw [X_inner,←coeff_ortho D.pairs,Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [←sub_smul,←sub_smul,real_inner_smul_left,real_inner_smul_right,mul_assoc]
  rfl

omit [Fintype E] in
theorem pack_affine (c : V → ℝ) (x : D.Z F) (m : ℝ) :
    D.pack F (fun i => c i • x) = D.pack F (fun i => (c i - m) • x) := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  funext u
  change D.L F u (c (D.e u) • x - c (D.f u) • x) =
    D.L F u ((c (D.e u)-m) • x - (c (D.f u)-m) • x)
  rw [←sub_smul,←sub_smul,sub_sub_sub_cancel_right]

omit [Fintype E] in
theorem expand (c : V → ℝ) (x : D.Z F) :
    ∃ a : J V → ℝ, D.pack F (fun i => c i • x) = ∑ j, a j • D.tensor j x := by
  obtain ⟨m,a,h⟩ := decompose c
  refine ⟨a,?_⟩
  rw [D.pack_affine c x m]
  change _ = ∑ j, a j • D.pack F (fun i => coeff j i • x)
  simp_rw [←map_smul]
  rw [←map_sum]
  apply congrArg (D.pack F)
  funext i
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_smul,←Finset.sum_smul,h]

variable {I : Type}

omit [Fintype E] in
theorem tensor_total (p : I → D.Z F)
    (hd : Dense (Submodule.span ℝ (range p) : Set (D.Z F)))
    (S : Submodule ℝ (D.H F)) (hs : ∀ j k, D.tensor j (p k) ∈ S) :
    Dense (S : Set (D.H F)) := by
  classical
  let T := Submodule.span ℝ (range p)
  have scalar : DenseRange (fun x : T => (x : D.Z F)) := by
    rw [DenseRange]
    exact hd.mono fun x hx => ⟨⟨x,hx⟩,rfl⟩
  have all : DenseRange (Pi.map (fun _ : V => fun x : T => (x : D.Z F))) :=
    DenseRange.piMap (fun _ => scalar)
  have image := WinterHilbert.dense (D.L F) D.e D.f all
  refine image.mono ?_
  rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
  change D.pack F (fun i => (g i : D.Z F)) ∈ S
  rw [← Finset.univ_sum_single (fun i => (g i : D.Z F)),map_sum]
  refine S.sum_mem fun i _ => ?_
  have h : Pi.single i (g i : D.Z F) = fun v => (Pi.single i (1:ℝ) : V → ℝ) v • (g i : D.Z F) := by
    funext v
    by_cases vi : v = i <;> simp [vi]
  rw [h]
  obtain ⟨a,ha⟩ := D.expand (Pi.single i (1:ℝ) : V → ℝ) (g i : D.Z F)
  rw [ha]
  refine S.sum_mem fun j _ => S.smul_mem _ ?_
  have inc : T ≤ S.comap (D.tensor j) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k,rfl⟩
    exact hs j k
  exact inc (g i).property

#print axioms tensor_inner
#print axioms expand
#print axioms tensor_total
end WinterHilbert.Cube
end
end

/- Source file Formal/Lean/WinterCosineLines.lean -/
section
open MeasureTheory Set Filter Topology WinterBridge
open scoped RealInnerProductSpace
noncomputable section
namespace WinterModes
open WinterBochner WinterGreen

set_option maxHeartbeats 850000
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

local notation "I" => Fin (Module.finrank ℝ W)

def radius (t : ℕ) : ℝ := (t:ℝ)+1

theorem radius_pos (t : ℕ) : 0 < radius t := by unfold radius; positivity

def factor (t : ℕ) : ℝ := Real.pi / (2 * radius t)

theorem factor_pos (t : ℕ) : 0 < factor t :=
  div_pos Real.pi_pos (mul_pos two_pos (radius_pos t))

def angle (t : ℕ) (u : ℝ) : ℝ := factor t * (u + radius t)

theorem angle_top (t : ℕ) : angle t (radius t) = Real.pi := by
  rw [angle,factor,← two_mul,div_mul_cancel₀ _ (mul_pos two_pos (radius_pos t)).ne']

def arg (t : ℕ) (m : I → ℕ) (k : I) (x : W) :=
  (m k : ℝ) * angle t ⟪stdOrthonormalBasis ℝ W k,x⟫

def mode (t : ℕ) (m : I → ℕ) (x : W) := ∏ k, Real.cos (arg t m k x)

def rest (t : ℕ) (m : I → ℕ) (i : I) (x : W) :=
  ∏ k ∈ Finset.univ.erase i, Real.cos (arg t m k x)

def freq (t : ℕ) {n : ℕ} (m : Fin n → ℕ) (k : Fin n) := (m k : ℝ) * factor t

section
omit [MeasurableSpace W] [BorelSpace W]
variable (t : ℕ) (m : Fin (Module.finrank ℝ W) → ℕ) (k : Fin (Module.finrank ℝ W)) (x : W)

theorem mode_smooth (p : WithTop ℕ∞) :
    ContDiff ℝ p (mode (W:=W) t m) := by
  unfold mode
  apply contDiff_prod
  intro j _
  unfold arg angle
  exact (contDiff_const.mul (contDiff_const.mul
    ((innerSL ℝ (stdOrthonormalBasis ℝ W j)).contDiff.add contDiff_const))).cos

theorem mode_split :
    mode t m x = Real.cos (arg t m k x) * rest t m k x :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm

theorem line_arg (s : ℝ) :
    arg t m k (x + s • stdOrthonormalBasis ℝ W k) =
      arg t m k x + freq t m k * s := by
  rw [arg,arg,inner_add_right,real_inner_smul_right,
    orthonormal_iff_ite.mp (stdOrthonormalBasis ℝ W).orthonormal k k,ite_eq_left rfl]
  unfold angle freq
  ring

theorem line_rest (s : ℝ) :
    rest t m k (x + s • stdOrthonormalBasis ℝ W k) = rest t m k x := by
  apply Finset.prod_congr rfl
  intro i hi
  rw [arg,arg,inner_add_right,real_inner_smul_right,
    orthonormal_iff_ite.mp (stdOrthonormalBasis ℝ W).orthonormal i k,
    ite_eq_right (Finset.mem_erase.mp hi).1,mul_zero,add_zero]

theorem line_d {f : W → ℝ} (hf : ContDiff ℝ 1 f) :
    HasDerivAt (fun s : ℝ => f (x + s • stdOrthonormalBasis ℝ W k)) (d k f x) 0 := by
  have H := (((hasDerivAt_id' (0:ℝ)).smul_const (stdOrthonormalBasis ℝ W k)).const_add x)
  have D := (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0 H
  simpa only [Function.comp_def,zero_smul,add_zero,one_smul,d] using D

theorem mode_d :
    d k (mode t m) x = - Real.sin (arg t m k x) * freq t m k * rest t m k x := by
  have H := line_d k x (mode_smooth (W:=W) t m 1)
  apply H.unique
  have D := (((hasDerivAt_id' (0:ℝ)).const_mul (freq t m k)).const_add
    (arg t m k x)).cos.mul_const (rest t m k x)
  simp only [mul_zero,add_zero,mul_one] at D
  apply D.congr_of_eventuallyEq
  exact Eventually.of_forall fun s => by dsimp only; rw [mode_split t m k,line_arg,line_rest]

end

#print axioms mode_d
#print axioms mode_smooth

end WinterModes
end
end

/- Source file Formal/Lean/WinterModes.lean -/
section
open MeasureTheory Set Filter Topology WinterBridge
open scoped RealInnerProductSpace
noncomputable section
namespace WinterModes
open WinterBochner WinterGreen

set_option maxHeartbeats 850000
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

local notation "I" => Fin (Module.finrank ℝ W)
variable (t : ℕ) (m : Fin (Module.finrank ℝ W) → ℕ) (k : Fin (Module.finrank ℝ W)) (x : W)

section
omit [MeasurableSpace W] [BorelSpace W]

theorem mode_dd :
    d k (d k (mode t m)) x = -(freq t m k)^2 * mode t m x := by
  have H := line_d k x (d_C1 k (mode_smooth (W:=W) t m 2))
  apply H.unique
  have D := (((((hasDerivAt_id' (0:ℝ)).const_mul (freq t m k)).const_add
    (arg t m k x)).sin.neg).mul_const (freq t m k)).mul_const (rest t m k x)
  simp only [mul_zero,add_zero,mul_one] at D
  rw [mode_split t m k x,show -(freq t m k)^2 * (Real.cos (arg t m k x) * rest t m k x) =
    -(Real.cos (arg t m k x) * freq t m k) * freq t m k * rest t m k x by ring]
  apply D.congr_of_eventuallyEq
  exact Eventually.of_forall fun s => by dsimp only; rw [mode_d,line_arg,line_rest,Pi.neg_apply]

theorem mode_negLap :
    negLap (mode t m) x =
      ((Real.pi / (2 * radius t))^2 * ∑ i, (m i : ℝ)^2) * mode t m x := by
  rw [negLap,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mode_dd,freq,factor]
  ring

theorem mode_wall : Wall t (mode (W:=W) t m) := by
  intro i y h
  rw [mode_d]
  have z : Real.sin (arg t m i y) = 0 := by
    rcases (abs_eq (radius_pos t).le).mp h with h | h
    · rw [arg,h,angle_top,Real.sin_nat_mul_pi]
    simp [arg,h,angle]
  rw [z,neg_zero,zero_mul,zero_mul]

end

/-- Symmetry of every coordinate operator, including equal total eigenvalues. -/
theorem mode_mixed (l : I → ℕ) :
    (∫ x in box W t, d k (mode t m) x * d k (mode t l) x) =
      freq t m k ^ 2 * ∫ x in box W t, mode t m x * mode t l x := by
  have H := green_dir t k (d k (mode t m)) (mode t l)
    (d_C1 k (mode_smooth (W:=W) t m 2)) (mode_smooth (W:=W) t l 1)
    (fun y hy => by rw [mode_wall (W:=W) t m k y hy,zero_mul])
  simp_rw [mode_dd,mul_assoc] at H
  rw [integral_const_mul,neg_mul] at H
  exact (neg_injective H.symm)

theorem mode_orthogonal {l : I → ℕ} (h : m ≠ l) :
    (∫ x in box W t, mode t m x * mode t l x) = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have e := (mode_mixed (W:=W) t m i l).symm.trans
    ((show (∫ x in box W t, d i (mode t m) x * d i (mode t l) x) =
       ∫ x in box W t, d i (mode t l) x * d i (mode t m) x from
         integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)).trans (mode_mixed t l i m))
  conv_rhs at e => arg 2; arg 2; ext x; rw [mul_comm]
  apply (mul_eq_zero.mp (show (freq t m i ^ 2 - freq t l i ^ 2) *
    (∫ x in box W t, mode t m x * mode t l x) = 0 by rw [sub_mul, e, sub_self])).resolve_left
  intro hn
  have ft := factor_pos t
  have p : 0 ≤ freq t m i := by unfold freq; positivity
  have q : 0 ≤ freq t l i := by unfold freq; positivity
  have he := (sq_eq_sq₀ p q).mp (sub_eq_zero.mp hn)
  have hc : (m i : ℝ) = (l i : ℝ) := mul_right_cancel₀ ft.ne' he
  exact hi (by exact_mod_cast hc)

#print axioms mode_wall
#print axioms mode_negLap
#print axioms mode_orthogonal

end WinterModes
end
end

/- Source file Formal/Lean/WinterModeLength.lean -/
section
open MeasureTheory Set Filter Topology WinterBridge
open scoped RealInnerProductSpace
noncomputable section
namespace WinterModes
open WinterBochner WinterGreen

set_option maxHeartbeats 850000
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

local notation "I" => Fin (Module.finrank ℝ W)
variable (t : ℕ) (m : Fin (Module.finrank ℝ W) → ℕ) (k : Fin (Module.finrank ℝ W)) (x : W)

def squareFactor (t l : ℕ) := if l = 0 then 2 * radius t else radius t

def lengthSq (t : ℕ) {n : ℕ} (m : Fin n → ℕ) := ∏ k, squareFactor t (m k)

theorem length_pos (t : ℕ) {n : ℕ} (m : Fin n → ℕ) : 0 < lengthSq t m := by
  apply Finset.prod_pos
  intro i _
  unfold squareFactor
  have ht := radius_pos t
  split <;> positivity

theorem cos_int (l : ℕ) :
    (∫ s in Icc (-(radius t)) (radius t), (Real.cos (l * angle t s))^2) =
      squareFactor t l := by
  have h := radius_pos t
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (neg_le_self h.le)]
  by_cases z : l = 0
  · simp [squareFactor,z,intervalIntegral.integral_const]
    ring
  have ne : (l : ℝ) * factor t ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr z) (factor_pos t).ne'
  simp only [angle,← mul_assoc]
  rw [intervalIntegral.integral_comp_add_right
    (fun s => Real.cos ((l:ℝ) * factor t * s)^2) (radius t),
    intervalIntegral.integral_comp_mul_left (fun s => Real.cos s ^ 2) ne,
    integral_cos_sq, neg_add_cancel, mul_zero,
    show (l : ℝ) * factor t * (radius t + radius t) = (l : ℝ) * Real.pi by
      rw [mul_assoc, ← angle_top t]; rfl,
    Real.sin_nat_mul_pi,Real.sin_zero,smul_eq_mul,squareFactor,ite_eq_right z]
  simp only [mul_zero,sub_zero,zero_add]
  have np := Real.pi_ne_zero
  have nl := Nat.cast_ne_zero (R:=ℝ) |>.mpr z
  unfold factor
  field_simp

theorem mode_sq :
    (∫ x in box W t, mode t m x ^ 2) = lengthSq t m := by
  rw [← (coords_preserving W).setIntegral_preimage_emb (coords_embedding W),coords_preimage]
  simp only [mode,arg,read_coord,← Finset.prod_pow,cell,volume_pi,Measure.restrict_pi_pi]
  rw [integral_fintype_prod_eq_prod (fun k : I => fun s : ℝ =>
    Real.cos ((m k : ℝ) * angle t s)^2)]
  exact Finset.prod_congr rfl fun i _ => cos_int t (m i)

#print axioms length_pos
#print axioms mode_sq

end WinterModes
end
end

/- Source file Formal/Lean/WinterModeNorm.lean -/
section
open MeasureTheory Set Filter Topology WinterBridge
open scoped RealInnerProductSpace
noncomputable section
namespace WinterModes
open WinterBochner WinterGreen

set_option maxHeartbeats 850000
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

local notation "I" => Fin (Module.finrank ℝ W)
variable (t : ℕ) (m : Fin (Module.finrank ℝ W) → ℕ) (k : Fin (Module.finrank ℝ W)) (x : W)

def normal (t : ℕ) (m : I → ℕ) (x : W) :=
  (Real.sqrt (lengthSq t m))⁻¹ * mode t m x

section
omit [MeasurableSpace W] [BorelSpace W]

theorem normal_smooth (p : WithTop ℕ∞) :
    ContDiff ℝ p (normal (W:=W) t m) :=
  contDiff_const.mul (mode_smooth (W:=W) t m p)

theorem d_const (a : ℝ) {f : W → ℝ} (hf : ContDiff ℝ 1 f) :
    d k (fun y => a * f y) x = a * d k f x := by
  unfold d
  rw [((hf.differentiable one_ne_zero x).hasFDerivAt.const_mul a).fderiv]
  rfl

theorem normal_wall : Wall t (normal (W:=W) t m) := by
  intro i y h
  unfold normal
  rw [d_const i y _ (mode_smooth t m 1), mode_wall t m i y h, mul_zero]

theorem normal_negLap :
    negLap (normal t m) x =
      ((Real.pi / (2 * radius t))^2 * ∑ i, (m i : ℝ)^2) * normal t m x := by
  have E (i : I) :
      d i (normal t m) = (fun y : W => (Real.sqrt (lengthSq t m))⁻¹ * d i (mode t m) y) :=
    funext fun y => d_const i y _ (mode_smooth t m 1)
  have L : negLap (normal t m) x = (Real.sqrt (lengthSq t m))⁻¹ * negLap (mode t m) x := by
    rw [negLap,negLap, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [E,d_const i x _ (d_C1 i (mode_smooth t m 2)),mul_neg]
  rw [L,mode_negLap,normal]
  ring

end

theorem normal_inner (l : I → ℕ) :
    (∫ x in box W t, normal t m x * normal t l x) = if m = l then 1 else 0 := by
  have E (x : W) : normal t m x * normal t l x =
      ((Real.sqrt (lengthSq t m))⁻¹ * (Real.sqrt (lengthSq t l))⁻¹) *
        (mode t m x * mode t l x) := by unfold normal; ring
  simp_rw [E]
  rw [integral_const_mul]
  by_cases h : m = l
  · subst l
    simp only [← sq,ite_true,mode_sq]
    rw [inv_pow,Real.sq_sqrt (length_pos t m).le,inv_mul_cancel₀ (length_pos t m).ne']
  rw [mode_orthogonal t m h,mul_zero,ite_eq_right h]

#print axioms normal_smooth
#print axioms normal_wall
#print axioms normal_negLap
#print axioms normal_inner

end WinterModes
end
end

/- Source file Formal/Lean/WinterModeLp.lean -/
section
open MeasureTheory Set Filter Topology WinterBridge
open scoped RealInnerProductSpace
noncomputable section
namespace WinterModes
open WinterBochner WinterGreen

set_option maxHeartbeats 850000
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

local notation "I" => Fin (Module.finrank ℝ W)
variable (t : ℕ) (m : Fin (Module.finrank ℝ W) → ℕ) (k : Fin (Module.finrank ℝ W)) (x : W)

open WinterHilbert

theorem mem_normal : MemLp (normal (W:=W) t m) 2 (flat W t) := by
  apply MemLp.of_bound (normal_smooth t m 1).continuous.aestronglyMeasurable
    ‖(Real.sqrt (lengthSq t m))⁻¹‖
  apply ae_of_all
  intro y
  rw [normal,norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  rw [mode,norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro j _
  rw [Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

def lp (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] (t : ℕ) (k : Fin (Module.finrank ℝ W) → ℕ) :
    Lp ℝ 2 (flat W t) :=
  (mem_normal t k).toLp _

theorem lp_ae : ⇑(lp W t m) =ᵐ[flat W t] normal t m := (mem_normal t m).coeFn_toLp

theorem lp_orthonormal (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] (t : ℕ) :
    Orthonormal ℝ (lp W t) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [L2.inner_def,← normal_inner (W:=W) t i j]
  change (∫ x, _ ∂flat W t) = (∫ x, normal t i x * normal t j x ∂flat W t)
  apply integral_congr_ae
  filter_upwards [lp_ae (W:=W) t i,lp_ae (W:=W) t j] with y hi hj
  rw [hi,hj,Real.inner_apply,mul_comm]

#print axioms lp_orthonormal
#print axioms lp_ae

end WinterModes
end
end
