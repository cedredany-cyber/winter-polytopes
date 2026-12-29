module
/- Daniel Kanaan, Winter Lean supplement 1.0.0. Lean module port.
   Files grouped in sections. Imports and visibility adapted for Lean 4.36.0. -/
public import Formal.Group21
public import Formal.Group14
public import Formal.Group15
public import Formal.Group16
public import Formal.Group19
public import Formal.Group09

@[expose] public section

/- Source file Formal/Lean/WinterCutSolve.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology Winter.Fibres
noncomputable section
namespace WinterShift
set_option maxHeartbeats 850000
variable {V : Type} [Fintype V] [DecidableEq V]

def Proper (S : Finset V) := S.Nonempty ∧ Sᶜ.Nonempty

structure Network (w : V → V → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ w i j
  sym : ∀ i j, w i j = w j i
  link : ∀ S : Finset V, Proper S → ∃ i ∈ S, ∃ j ∈ Sᶜ, 0 < w i j

theorem network {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (P : Gaps V W) (h : Function.Injective P.a) (hp : ∀ i, P.probability i ≠ 0) :
    Network P.weight := by
  refine ⟨P.weight_nonneg,P.weight_symm h,?_⟩
  intro S hs
  obtain ⟨i,hi,mi⟩ := S.exists_max_image P.a hs.1
  obtain ⟨j,hj,mj⟩ := Sᶜ.exists_max_image P.a hs.2
  have ne : P.a i ≠ P.a j := h.ne (fun e => Finset.mem_compl.mp hj (e ▸ hi))
  rcases ne.lt_or_gt with lt|lt
  · obtain ⟨k,up,hk⟩ := P.upward h hp i ⟨j,lt⟩
    exact ⟨i,hi,k,Finset.mem_compl.mpr (fun z => up.not_ge (mi k z)),hk⟩
  · obtain ⟨k,up,hk⟩ := P.upward h hp j ⟨i,lt⟩
    have mem : k ∈ S := by
      by_contra z
      exact up.not_ge (mj k (Finset.mem_compl.mpr z))
    exact ⟨k,mem,j,hj,(P.weight_symm h j k) ▸ hk⟩

def lap (w : V → V → ℝ) (x : V → ℝ) (i : V) :=
   ∑ j, w i j * (x i - x j)

def push (u : V → ℝ) (S : Finset V) (ε : ℝ) (i : V) :=
   u i + if i ∈ S then ε else 0

variable {w : V → V → ℝ}

theorem zero_part (n : Network w) (x : V → ℝ) (S : Finset V) :
    ∑ i ∈ S, ∑ j ∈ S, w i j * (x i - x j) = 0 := by
  let a i j := w i j * (x i - x j)
  have he : (∑ i ∈ S, ∑ j ∈ S, a i j) = -(∑ i ∈ S, ∑ j ∈ S, a i j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [a]
    rw [n.sym j i]
    ring
  change (∑ i ∈ S, ∑ j ∈ S, a i j) = 0
  linarith

theorem flow (n : Network w) (x : V → ℝ) (S : Finset V) :
    ∑ i ∈ S, lap w x i = ∑ i ∈ S, ∑ j ∈ Sᶜ, w i j * (x i - x j) := by
  simp_rw [lap,← Finset.sum_add_sum_compl S,Finset.sum_add_distrib]
  rw [zero_part n x S,zero_add]

theorem positive (n : Network w) {S : Finset V} (hs : Proper S)
    {x : V → ℝ} (high : ∀ i ∈ S, ∀ j ∈ Sᶜ, x j < x i) :
    0 < ∑ i ∈ S, lap w x i := by
  rw [flow n]
  obtain ⟨i,hi,j,hj,pos⟩ := n.link S hs
  have nn (a) (ha : a ∈ S) (b) (hb : b ∈ Sᶜ) :
      0 ≤ w a b * (x a - x b) := mul_nonneg (n.nn _ _) (sub_nonneg.mpr (high a ha b hb).le)
  exact Finset.sum_pos' (fun a ha => Finset.sum_nonneg (nn a ha))
    ⟨i,hi,Finset.sum_pos' (nn i hi) ⟨j,hj,mul_pos pos (sub_pos.mpr (high i hi j hj))⟩⟩

theorem push_pos (n : Network w) {S : Finset V} (hs : Proper S)
    (u : V → ℝ) {ε : ℝ} (he : 0 < ε) :
    0 < ∑ i ∈ S, (lap w (push u S ε) i - lap w u i) := by
  have eq (i) : lap w (push u S ε) i - lap w u i = lap w (push 0 S ε) i := by
    unfold lap
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [push,Pi.zero_apply]
    ring
  simp_rw [eq]
  apply positive n hs
  intro i hi j hj
  simpa [push,hi,Finset.mem_compl.mp hj] using he

theorem flat (n : Network w) (x : V → ℝ) (e : ∀ i, lap w x i = 0) :
    ∀ i j, x i = x j := by
  have le (i j) : x i ≤ x j := by
    by_contra! h
    let S := Finset.univ.filter fun k => x i ≤ x k
    have hs : Proper S := by
      exact ⟨⟨i,by simp [S]⟩,⟨j,by simp [S,h]⟩⟩
    have pos := positive n (x:=x) hs (by
      intro a ha b hb
      exact lt_of_lt_of_le (lt_of_not_ge (fun z => Finset.mem_compl.mp hb
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩))) (Finset.mem_filter.mp ha).2)
    simp [e] at pos
  exact fun i j => le_antisymm (le i j) (le j i)

variable [Nonempty V]

def pinned (w : V → V → ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun x i := lap w x i + ∑ j, x j
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,lap,Finset.sum_add_distrib,add_sub_add_comm, mul_add]
    ring
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,lap,← mul_sub,mul_add,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem solve (n : Network w) (f : V → ℝ) (zero : ∑ i, f i = 0) :
    ∃ x : V → ℝ, (∑ i, x i = 0) ∧ ∀ i, lap w x i + f i = 0 := by
  have total (x : V → ℝ) : ∑ i, pinned w x i = Fintype.card V * ∑ i, x i := by
    change (∑ i, (lap w x i + ∑ j, x j)) = _
    rw [Finset.sum_add_distrib,show ∑ i, lap w x i = 0 from zero_part n x Finset.univ]
    simp
  have card : (Fintype.card V : ℝ) ≠ 0 := by positivity
  have inj : Function.Injective (pinned w) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have t := total x
    rw [hx] at t
    have z := (mul_eq_zero.mp (show (Fintype.card V : ℝ) * ∑ i, x i = 0 by
      rw [← t];simp)).resolve_left card
    have constant := flat n x (fun i => by
      have hh : lap w x i + (∑ j, x j) = 0 := congrFun hx i
      simpa only [z,add_zero] using hh)
    funext i
    have zi : ∑ j, x j = Fintype.card V * x i := by
      conv_lhs => arg 2;ext j;rw [constant j i]
      simp
    exact (mul_eq_zero.mp (zi.symm.trans z)).resolve_left card
  obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp inj (-f)
  have t := total x
  rw [hx] at t
  have z := (mul_eq_zero.mp (show (Fintype.card V : ℝ) * ∑ i, x i = 0 by
    rw [← t];simp [zero])).resolve_left card
  refine ⟨x,z,fun i => ?_⟩
  have e : lap w x i + (∑ j, x j) = -f i := congrFun hx i
  rw [z,add_zero] at e
  exact add_eq_zero_iff_eq_neg.mpr e

#print axioms network
#print axioms flow
#print axioms positive
#print axioms push_pos
#print axioms flat
#print axioms solve
end WinterShift
end
end

/- Source file Formal/Lean/WinterCutOrder.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner
open scoped RealInnerProductSpace
noncomputable section
namespace WinterShift
set_option maxHeartbeats 850000
variable {V W : Type} [Fintype V] [DecidableEq V]

/-- Every gap between adjacent levels is small if no proper cut is separated. -/
theorem spread (x : V → ℝ) {ε : ℝ} (he : 0 < ε)
    (cut : ∀ S : Finset V, Proper S → ¬ ∀ i ∈ S, ∀ j ∈ Sᶜ, ε ≤ x i - x j)
    (i j : V) : |x i-x j| ≤ Fintype.card V * ε := by
  let low (i : V) := Finset.univ.filter fun k => x k ≤ x i
  have aux (a b : V) : x a - x b ≤ ((low a).card:ℝ) * ε := by
    induction a using (measure fun k => (low k).card).wf.induction with
    | h a ih =>
      by_cases small : x a ≤ x b
      · exact (sub_nonpos.mpr small).trans (by positivity)
      let S := Finset.univ.filter fun k => x a ≤ x k
      have hs : Proper S := ⟨⟨a,by simp [S]⟩,⟨b,by simp [S,lt_of_not_ge small]⟩⟩
      have t := cut S hs
      push Not at t
      obtain ⟨k,hk,l,hl,close⟩ := t
      have la : x l < x a := lt_of_not_ge (fun z =>
        Finset.mem_compl.mp hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩))
      have sub : low l ⊂ low a := by
        refine ⟨?_,fun back => la.not_ge (Finset.mem_filter.mp (back
          (show a ∈ low a by simp [low]))).2⟩
        intro t ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ht).2.trans la.le⟩
      have cnt := Finset.card_lt_card sub
      have hh := ih l cnt
      have bound : ((low l).card:ℝ) + 1 ≤ (low a).card := by exact_mod_cast cnt
      have ak := (Finset.mem_filter.mp hk).2
      linarith [mul_le_mul_of_nonneg_right bound he.le]
  have bd (a b) : x a - x b ≤ Fintype.card V * ε :=
    (aux a b).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (low a).card_le_univ) he.le)
  exact abs_sub_le_iff.mpr ⟨bd i j,bd j i⟩

variable [Nonempty V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

omit [DecidableEq V] in
theorem total_repr (r : V → W) (b : V → ℝ) (S : Finset V) :
    (∑ i ∈ S, mass r b i) =
      ∫ x, ∑ i ∈ S, (domain r b i).indicator (1 : W → ℝ) x ∂stdGaussian W := by
  change _ = ∫ x, ∑ i ∈ S, (domain r b i).indicator (fun _ => (1:ℝ)) x ∂stdGaussian W
  rw [integral_finsetSum _ (fun i _ =>
    (integrable_const (1 : ℝ)).indicator (meas r b i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator (meas r b i),setIntegral_const,smul_eq_mul,mul_one]
  rfl

omit [DecidableEq V] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem block (r : V → W) (b : V → ℝ) (S : Finset V) (x : W)
    (i : V) (hi : x ∈ domain r b i) (one : ∀ j, x ∈ domain r b j → j = i)
    [DecidablePred fun i => i ∈ S] :
    (∑ j ∈ S, (domain r b j).indicator (1 : W → ℝ) x) = if i ∈ S then 1 else 0 := by
  split
  next mem =>
    rw [Finset.sum_eq_single_of_mem i mem (fun j _ ne =>
      indicator_of_notMem (fun hj => ne (one j hj)) _),indicator_of_mem hi]
    rfl
  next no =>
    exact Finset.sum_eq_zero fun j hj => indicator_of_notMem
      (fun h => no (one j h ▸ hj)) _

theorem unit_sum {r : V → W} (hr : Function.Injective r) (b : V → ℝ) :
    ∑ i, mass r b i = 1 := by
  rw [total_repr]
  have eq : (fun x => ∑ i, (domain r b i).indicator (1 : W → ℝ) x)
      =ᵐ[stdGaussian W] (fun _ => (1:ℝ)) := by
    filter_upwards [separated hr b] with x hx
    obtain ⟨i,hi,hu⟩ := hx
    rw [block r b _ x i hi hu,ite_eq_left (Finset.mem_univ _)]
  rw [integral_congr_ae eq,integral_const,probReal_univ,one_smul]

theorem dominates {r : V → W} (hr : Function.Injective r)
    {b c : V → ℝ} (S : Finset V)
    (le : ∀ i ∈ S, ∀ j ∈ Sᶜ, c i - c j ≤ b i - b j) :
    ∑ i ∈ S, mass r c i ≤ ∑ i ∈ S, mass r b i := by
  rw [total_repr,total_repr]
  have it (u : V → ℝ) := integrable_finsetSum S (fun i _ =>
    (integrable_const (μ:=stdGaussian W) (1:ℝ)).indicator (meas r u i))
  refine integral_mono_ae (it c) (it b) ?_
  filter_upwards [separated hr b,separated hr c] with x h1 h2
  obtain ⟨i,hi,ui⟩ := h2
  obtain ⟨j,hj,uj⟩ := h1
  rw [block r c _ x i hi ui,block r b _ x j hj uj]
  by_cases a : i ∈ S
  · have m : j ∈ S := by
      by_contra n
      have e := le _ a _ (Finset.mem_compl.mpr n)
      have v : ⟪r j,x⟫ + c j ≤ ⟪r i,x⟫ + c i := by
        rw [show ⟪r i,x⟫ + c i = top r c x from hi]
        exact Finset.le_sup' (fun k => ⟪r k,x⟫+c k) (Finset.mem_univ _)
      have t : x ∈ domain r b i := by
        apply le_antisymm (Finset.le_sup' (fun k => ⟪r k,x⟫+b k) (Finset.mem_univ _))
        change top r b x ≤ _
        rw [← show ⟪r j,x⟫ + b j = top r b x from hj]
        linarith
      exact n (uj i t ▸ a)
    simp [m,a]
  · simp [a]
    split <;> norm_num

#print axioms spread
#print axioms total_repr
#print axioms unit_sum
#print axioms dominates
end WinterShift
end
end

/- Source file Formal/Lean/WinterPrediction.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner WinterSlice Winter.Fibres
open scoped RealInnerProductSpace
noncomputable section
namespace WinterShift
set_option maxHeartbeats 1300000
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable {r : ℝ → V → W} {b : ℝ → V → ℝ} {a : W} {v : V → W} {s : ℝ} {B : V → ℝ}

def trial (B u : V → ℝ) (s t : ℝ) (i : V) := B i + (t-s) * u i

omit [Fintype V] [DecidableEq V] [Nonempty V] in
theorem origin (B u : V → ℝ) (s : ℝ) : trial B u s s = B := by ext; simp [trial]

def force (P : Gaps V W) (a : W) (v : V → W) (i : V) :=
   ∑ j ∈ Finset.univ.erase i, ∫ y, P.direct (Gaps.scalar (fun _ => 1))
     (frame a v 0) i j y ∂stdGaussian W

theorem predict (ha : ‖a‖ = 1) (h : Function.Injective (fun i => ⟪a,r s i⟫))
    (hp : ∀ i, mass (r s) B i ≠ 0) (dr : ∀ i, HasDerivAt (fun t => r t i) (v i) s)
    (u : V → ℝ) (i : V) :
    HasDerivAt (fun t => mass (r t) (trial B u s t) i)
      (lap (frame a (r s) B).weight u i + force (frame a (r s) B) a v i) s := by
  let P := frame a (r s) B
  let T : Gaps V W := Gaps.scalar (fun _ => 1)
  have hn : ∀ i, P.probability i ≠ 0 :=
    fun i => by unfold P; rw [frame_mass ha]; exact hp i
  have reg := P.regular_of_strict h (P.strict_of_probability h hn)
  have db (i : V) : HasDerivAt (fun t => trial B u s t i) (u i) s := by
    simpa [trial] using (((hasDerivAt_id' s).sub_const s).mul_const (u i)).const_add (B i)
  have D := mass_derivative (b:=trial B u s) ha h (by rw [origin]; exact hp) dr db i
  rw [origin] at D
  convert D using 1
  unfold lap force
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),sub_self,mul_zero,add_zero,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have lin : P.direct T (frame a v u) i j =
      (fun y => P.direct T (Gaps.scalar u) i j y + P.direct T (frame a v 0) i j y) := by
    ext y
    simp only [Gaps.direct,Gaps.face,Gaps.score,Gaps.versus,Gaps.scalar,frame,
      Pi.zero_apply,sub_self,zero_apply]
    ring
  change P.weight i j * _ + _ = ∫ y, P.direct T (frame a v u) i j y ∂stdGaussian W
  rw [lin,integral_add (P.direct_int T (Gaps.scalar u) h reg hj)
    (P.direct_int T (frame a v 0) h reg hj)]
  unfold T
  simp_rw [Gaps.direct_delta,integral_mul_const]
  rfl

#print axioms predict
end WinterShift
end
end

/- Source file Formal/Lean/WinterResponse.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner WinterSlice Winter.Fibres
open scoped RealInnerProductSpace
noncomputable section
namespace WinterShift
set_option maxHeartbeats 1300000
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable {r : ℝ → V → W} {b : ℝ → V → ℝ} {a : W} {v : V → W} {s : ℝ} {B : V → ℝ}

theorem connected (ha : ‖a‖ = 1) {R : V → W} (h : Function.Injective (fun i => ⟪a,R i⟫))
    (hp : ∀ i, mass R B i ≠ 0) : Network (frame a R B).weight :=
  network _ h (fun i => by rw [frame_mass ha]; exact hp i)

theorem respond (ha : ‖a‖ = 1) (h : Function.Injective (fun i => ⟪a,r s i⟫))
    (hp : ∀ i, mass (r s) B i ≠ 0) (dr : ∀ i, HasDerivAt (fun t => r t i) (v i) s)
    (inj : ∀ᶠ t in 𝓝 s, Function.Injective (r t)) :
    ∃ u : V → ℝ, (∑ i, u i = 0) ∧ ∀ i, lap (frame a (r s) B).weight u i +
      force (frame a (r s) B) a v i = 0 := by
  apply solve (connected ha h hp)
  have D := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => predict ha h hp dr 0 i)
  simp only [lap,Pi.zero_apply,sub_self,mul_zero,Finset.sum_const_zero,zero_add] at D
  refine D.unique ((hasDerivAt_const s (1:ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [inj] with t ht using unit_sum ht _

theorem positive_cut (ha : ‖a‖ = 1) (h : Function.Injective (fun i => ⟪a,r s i⟫))
    (hp : ∀ i, mass (r s) B i ≠ 0) (dr : ∀ i, HasDerivAt (fun t => r t i) (v i) s)
    {u : V → ℝ} (eq : ∀ i, lap (frame a (r s) B).weight u i +
      force (frame a (r s) B) a v i = 0)
    {S : Finset V} (hs : Proper S) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝[≠] s, 0 <
      ((∑ i ∈ S, mass (r t) (trial B (push u S ε) s t) i) -
       ∑ i ∈ S, mass (r s) B i) / (t-s) := by
  have D := HasDerivAt.fun_sum (u:=S) (fun i _ => predict ha h hp dr (push u S ε) i)
  have H := push_pos (connected ha h hp) hs u he
  have M := hasDerivAt_iff_tendsto_slope.mp D
  have pos : 0 < ∑ i ∈ S, (lap (frame a (r s) B).weight (push u S ε) i +
      force (frame a (r s) B) a v i) := by
    refine H.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    linarith [eq i]
  filter_upwards [M.eventually (lt_mem_nhds pos)] with t ht
  simpa only [slope_def_field,origin] using ht

#print axioms connected
#print axioms respond
#print axioms positive_cut
end WinterShift
end
end

/- Source file Formal/Lean/WinterStill.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner WinterSlice Winter.Fibres
open scoped RealInnerProductSpace
noncomputable section
namespace WinterShift
set_option maxHeartbeats 1300000
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable {r : ℝ → V → W} {b : ℝ → V → ℝ} {a : W} {v : V → W} {s : ℝ} {B : V → ℝ}
variable {l : Filter ℝ} [l.IsCountablyGenerated]

omit [DecidableEq V] in
theorem mass_limit (hr : Function.Injective (r s))
    (lim : ∀ i, Tendsto (fun t => r t i) l (𝓝 (r s i))) (B : V → ℝ) (i : V) :
    Tendsto (fun t => mass (r t) B i) l (𝓝 (mass (r s) B i)) := by
  let F (t : ℝ) := (domain (r t) B i).indicator (1 : W → ℝ)
  have E (t : ℝ) : mass (r t) B i = ∫ x, F t x ∂stdGaussian W :=
    (integral_indicator_one (meas (r t) B i)).symm
  simp_rw [E]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    (.of_forall fun t => (measurable_const.indicator (meas (r t) B i)).aestronglyMeasurable)
    (.of_forall fun t => Eventually.of_forall fun x => ?_) (integrable_const _) ?_
  · simp only [F,Set.indicator]
    split <;> simp
  filter_upwards [separated hr B] with x hx
  obtain ⟨k,hk,huniq⟩ := hx
  have L (j : V) : Tendsto (fun t => ⟪r t j,x⟫ + B j) l (𝓝 (⟪r s j,x⟫ + B j)) :=
    ((lim j).inner tendsto_const_nhds).add_const _
  have win : ∀ᶠ t in l, ∀ j, j ≠ k → ⟪r t j,x⟫ + B j < ⟪r t k,x⟫ + B k := by
    refine eventually_all.mpr fun j => ?_
    by_cases ne : j = k
    · exact .of_forall fun t n => False.elim (n ne)
    have lt : ⟪r s j,x⟫ + B j < ⟪r s k,x⟫ + B k := by
      rw [show ⟪r s k,x⟫ + B k = top (r s) B x from hk]
      exact lt_of_le_of_ne (Finset.le_sup' (fun a => ⟪r s a,x⟫+B a) (Finset.mem_univ _))
        (fun eq => ne (huniq j eq))
    exact ((L j).eventually_lt (L k) lt).mono fun _ ht _ => ht
  apply tendsto_const_nhds.congr'
  filter_upwards [win] with t ht
  have cur : x ∈ domain (r t) B k := by
    apply le_antisymm (Finset.le_sup' (fun a => ⟪r t a,x⟫+B a) (Finset.mem_univ _))
    exact Finset.sup'_le _ _ (fun j _ => (eq_or_ne j k).elim
      (fun e => e ▸ le_rfl) (fun ne => (ht j ne).le))
  by_cases ne : i = k
  · subst i
    exact (indicator_of_mem hk _).trans (indicator_of_mem cur _).symm
  have no : x ∉ domain (r t) B i := by
    intro hi
    exact (ht i ne).ne (Eq.trans hi (Eq.symm cur))
  unfold F
  rw [indicator_of_notMem (fun hj => ne (huniq i hj)),indicator_of_notMem no]

theorem test_shift {R : V → W} (ha : ‖a‖ = 1) (h : Function.Injective (fun i => ⟪a,R i⟫))
    (hp : ∀ i, mass R B i ≠ 0) {S : Finset V} (hs : Proper S)
    {ε : ℝ} (he : 0 < ε) : ∃ δ, 0 < δ ∧ δ < ε ∧
      ∑ i ∈ S, mass R B i < ∑ i ∈ S, mass R (push B S δ) i := by
  let R₀ : ℝ → V → W := fun _ => R
  have D (i : V) : HasDerivAt (fun t => R₀ t i) ((0:V → W) i) 0 :=
    hasDerivAt_const _ _
  have eq (i : V) : lap (frame a R B).weight 0 i + force (frame a R B) a 0 i = 0 := by
    have H := predict (r:=R₀) ha h hp D 0 i
    have Z (t : ℝ) : trial B 0 0 t = B := by ext; simp [trial]
    simp_rw [Z] at H
    exact H.unique (hasDerivAt_const (0:ℝ) (mass R B i))
  have H := positive_cut (r:=R₀) ha h hp D eq hs zero_lt_one
  obtain ⟨t,ht,ht0,htε⟩ := ((H.filter_mono (nhdsGT_le_nhdsNE _)).and
    ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and (eventually_lt_nhds he |>.filter_mono nhdsWithin_le_nhds))).exists
  have idt : trial B (push 0 S 1) 0 t = push B S t := by
    ext i
    by_cases mem : i ∈ S <;> simp [push,trial,mem]
  rw [idt,sub_zero] at ht
  exact ⟨t,ht0,htε,sub_pos.mp ((div_pos_iff_of_pos_right ht0).mp ht)⟩

#print axioms mass_limit
#print axioms test_shift
end WinterShift
end
end

/- Source file Formal/Lean/WinterOffset.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner WinterSlice Winter.Fibres
open scoped RealInnerProductSpace
noncomputable section
namespace WinterShift
set_option maxHeartbeats 1300000
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable {r : ℝ → V → W} {b : ℝ → V → ℝ} {a : W} {v : V → W} {s : ℝ} {B : V → ℝ}
variable {l : Filter ℝ}

omit [Nonempty V] in
theorem vanish (x : ℝ → V → ℝ)
    (test : ∀ ε : ℝ, 0 < ε → ∀ S : Finset V, Proper S → ∀ᶠ t in l,
      ¬ ∀ i ∈ S, ∀ j ∈ Sᶜ, ε ≤ x t i - x t j) (i j : V) :
    Tendsto (fun t => x t i - x t j) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let c : ℝ := Fintype.card V
  have hc : 0 ≤ c := by unfold c; positivity
  let δ := ε / (c+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hlt : c * δ < ε := by
    unfold δ
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith
  have good : ∀ᶠ t in l, ∀ S : Finset V, Proper S →
      ¬ ∀ i ∈ S, ∀ j ∈ Sᶜ, δ ≤ x t i - x t j := by
    refine eventually_all.mpr fun S => ?_
    by_cases h : Proper S
    · exact (test δ hd S h).mono fun _ ht _ => ht
    · exact .of_forall fun _ h' => (h h').elim
  filter_upwards [good] with t ht
  simpa only [Real.dist_eq,sub_zero] using (spread (x t) hd ht i j).trans_lt hlt

theorem continuity [l.IsCountablyGenerated]
    (ha : ‖a‖ = 1) (h : Function.Injective (fun i => ⟪a,r s i⟫))
    (hp : ∀ i, mass (r s) B i ≠ 0) (lim : ∀ i, Tendsto (fun t => r t i) l (𝓝 (r s i)))
    (inj : ∀ᶠ t in l, Function.Injective (r t))
    (fixed : ∀ᶠ t in l, mass (r t) (b t) = mass (r s) B) (i j : V) :
    Tendsto (fun t => b t i - b t j) l (𝓝 (B i-B j)) := by
  have hr : Function.Injective (r s) := fun i j eq => h (by dsimp; rw [eq])
  let x (t : ℝ) (i : V) := b t i - B i
  suffices tend : Tendsto (fun t => x t i - x t j) l (𝓝 0) by
    have H := tend.add_const (B i - B j)
    rw [zero_add] at H
    exact H.congr' (.of_forall fun t => by unfold x; ring)
  apply vanish
  intro ε he S hs
  obtain ⟨δ,_,hd,better⟩ := test_shift ha h hp hs he
  have H := tendsto_finsetSum S (fun k _ => mass_limit hr lim (push B S δ) k)
  filter_upwards [inj,fixed,H.eventually (lt_mem_nhds better)] with t ht eq lt
  intro bound
  have cmp : ∑ i ∈ S, mass (r t) (push B S δ) i ≤ ∑ i ∈ S, mass (r t) (b t) i := by
    apply dominates ht
    intro k hk m hm
    have e := bound k hk m hm
    unfold x at e
    simp only [push,ite_eq_left hk,ite_eq_right (Finset.mem_compl.mp hm)]
    linarith
  rw [eq] at cmp
  exact lt.not_ge cmp

#print axioms vanish
#print axioms continuity
end WinterShift
end
end

/- Source file Formal/Lean/WinterShiftDerivative.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner WinterSlice Winter.Fibres
open scoped RealInnerProductSpace
noncomputable section
namespace WinterShift
set_option maxHeartbeats 1300000
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable {r : ℝ → V → W} {b : ℝ → V → ℝ} {a : W} {v : V → W} {s : ℝ} {B : V → ℝ}

theorem sensitivity (ha : ‖a‖ = 1) (h : Function.Injective (fun i => ⟪a,r s i⟫))
    (hp : ∀ i, mass (r s) B i ≠ 0) (dr : ∀ i, HasDerivAt (fun t => r t i) (v i) s)
    (inj : ∀ᶠ t in 𝓝 s, Function.Injective (r t))
    (fixed : ∀ᶠ t in 𝓝 s, mass (r t) (b t) = mass (r s) B)
    (base : b s = B) :
    ∃ u : V → ℝ, (∑ i, u i = 0) ∧ ∀ i j,
      HasDerivAt (fun t => b t i - b t j) (u i - u j) s := by
  obtain ⟨u,hu,eq⟩ := respond ha h hp dr inj
  refine ⟨u,hu,fun i j => ?_⟩
  let x (t : ℝ) (k : V) := (b t k - B k)/(t-s) - u k
  suffices tend : Tendsto (fun t => x t i - x t j) (𝓝[≠] s) (𝓝 0) by
    have H := tend.add_const (u i - u j)
    rw [zero_add] at H
    rw [hasDerivAt_iff_tendsto_slope]
    apply H.congr'
    exact .of_forall fun t => by rw [slope_def_field]; simp only [x,base]; ring
  apply vanish
  intro ε he S hs
  filter_upwards [positive_cut ha h hp dr eq hs he,inj.filter_mono nhdsWithin_le_nhds,
    fixed.filter_mono nhdsWithin_le_nhds] with t slope ht same
  intro bound
  let c := trial B (push u S ε) s t
  have cmp (k) (hk : k ∈ S) (m) (hm : m ∈ Sᶜ) :
      ε + (u k - u m) ≤ ((b t k-B k)-(b t m-B m))/(t-s) := by
    have e := bound k hk m hm
    unfold x at e
    rw [sub_div]
    linarith
  rcases div_pos_iff.mp slope with ⟨pos,dt⟩|⟨neg,dt⟩
  · have le : ∑ k ∈ S, mass (r t) c k ≤ ∑ k ∈ S, mass (r t) (b t) k := by
      apply dominates ht
      intro k hk m hm
      have z := (le_div_iff₀ dt).mp (cmp k hk m hm)
      simp only [c,trial,push,ite_eq_left hk,ite_eq_right (Finset.mem_compl.mp hm)]
      linarith
    rw [same] at le
    exact (sub_pos.mp pos).not_ge le
  · have le : ∑ k ∈ S, mass (r t) (b t) k ≤ ∑ k ∈ S, mass (r t) c k := by
      apply dominates ht
      intro k hk m hm
      have z := (le_div_iff_of_neg dt).mp (cmp k hk m hm)
      simp only [c,trial,push,ite_eq_left hk,ite_eq_right (Finset.mem_compl.mp hm)]
      linarith
    rw [same] at le
    exact (sub_neg.mp neg).not_ge le

open WinterVariation
variable {α : V → ℝ} (p : Path α r b) [Nontrivial W]

include p in
theorem path_derivative (hs : s ∈ I) :
    ∃ u : V → ℝ, (∑ i, u i = 0) ∧ ∀ i j,
      HasDerivAt (fun t => b t i - b t j) (u i - u j) s := by
  obtain ⟨a,ha,h⟩ := choose_axis (p.distinct s hs)
  have m (t) (ht : t ∈ I) : mass (r t) (b t) = α := masses (p.distinct t ht) (p.best t ht)
  refine sensitivity (B:=b s) ha h ?_ (p.dr s hs) ?_ ?_ rfl
  · intro i
    rw [m s hs]
    exact (p.pos i).ne'
  · filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht using p.distinct t ht
  · filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht using (m t ht).trans (m s hs).symm

theorem actual_sheet (hs : s ∈ I) :
    ∃ (n : ℕ) (q : Sheet p s (Fin n)) (a : W), Good (r s) a ∧ WinterStar.Edges q.e q.f ∧
      (∀ u, q.μ u = layer a (frame a (r s) (b s)) (q.e u) (q.f u)) ∧ ∑ i, q.db i = 0 := by
  obtain ⟨d,hd,diff⟩ := path_derivative p hs
  obtain ⟨n,q,a,g,L,eq,e⟩ := sheet_exists p hs diff
  exact ⟨n,q,a,g,L,eq,by rw [e]; exact hd⟩

#print axioms sensitivity
#print axioms path_derivative
#print axioms actual_sheet
end WinterShift
end
end

/- Source file Formal/Lean/WinterShiftSecond.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner WinterSlice Winter.Fibres
open scoped RealInnerProductSpace
noncomputable section
namespace WinterShift
set_option maxHeartbeats 1300000
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable {r : ℝ → V → W} {b : ℝ → V → ℝ} {a : W} {v : V → W} {s : ℝ} {B : V → ℝ}
open WinterVariation
variable {α : V → ℝ} (p : Path α r b) [Nontrivial W]

theorem surface_sheet (hs : s ∈ I) :
    ∃ (n : ℕ) (q : Sheet p s (Fin n)), WinterStar.Edges q.e q.f ∧
      (∀ u, q.μ u = surfaces p hs (q.e u) (q.f u)) ∧ ∑ i, q.db i = 0 := by
  obtain ⟨d,hd,diff⟩ := path_derivative p hs
  obtain ⟨n,q,L,m,e⟩ := matched p hs diff
  exact ⟨n,q,L,m,by rw [e]; exact hd⟩

theorem actual_first (hs : s ∈ I) :
    HasDerivAt (obj α r) (WinterVariation.slope p s) s := by
  obtain ⟨_,q,_⟩ := surface_sheet p hs
  exact first q hs

/-- The actual second variation, with physical Gaussian surface measures and
no analytic chart or volume inequality as input. -/
theorem actual_second (hs : s ∈ I) :
    ∃ (n : ℕ) (q : Sheet p s (Fin n)), WinterStar.Edges q.e q.f ∧
      (∀ u, q.μ u = surfaces p hs (q.e u) (q.f u)) ∧ (∑ i, q.db i = 0) ∧
      HasDerivAt (deriv (obj α r)) (jump q - energy q -
        ∑ u, coeff q u * (rate r (q.e u) (q.f u))^2) s := by
  obtain ⟨n,q,L,m,h⟩ := surface_sheet p hs
  refine ⟨n,q,L,m,h,(second q hs).congr_of_eventuallyEq ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht using (actual_first p ht).deriv

#print axioms surface_sheet
#print axioms actual_first
#print axioms actual_second
end WinterShift
end
end

/- Source file Formal/Lean/WinterEndpointRecover.lean -/
section
open Set MeasureTheory Filter Topology WinterCells WinterRadial WinterVariation WinterWinner
open scoped RealInnerProductSpace
noncomputable section
namespace WinterEndpoint
set_option maxHeartbeats 1350000

variable {V W Y : Type} [Fintype V] [DecidableEq V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W] [MeasurableSpace Y]
  {α : V → ℝ} {b : ℝ → V → ℝ} {P Q : V → W}

/-- The two labels are the complete set of maximizers of one linear functional. -/
def Adjacent (P : V → W) (i j : V) := i ≠ j ∧ ∃ x, strictPair P 0 i j x

def Contracts (P Q : V → W) :=
  ∀ i j, Adjacent P i j → ‖Q i-Q j‖ ≤ ‖P i-P j‖

omit [BorelSpace W] [FiniteDimensional ℝ W] in
theorem sign (h : Contracts P Q)
    {μ : V → V → Measure W} {ρ : W → ℝ} (surf : Area P 0 ρ μ) :
    formula (lift P Q) μ ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j hj => ?_
  have ne := (Finset.mem_erase.mp hj).1.symm
  by_cases e : ∃ x, strictPair P 0 i j x
  · have hs := pow_le_pow_left₀ (norm_nonneg _) (h i j ⟨ne,e⟩) 2
    refine mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg ?_
    unfold rate
    rw [(test_endpoints P Q).1,(test_endpoints P Q).2]
    exact sub_nonpos.mpr hs
  · have z := surf.support i j ne
    rw [ae_iff] at z
    have hu : {x | ¬strictPair P 0 i j x} = Set.univ :=
      Set.eq_univ_of_forall fun x h => e ⟨x,h⟩
    rw [hu] at z
    simp [Measure.real_def,z]

variable [Nonempty V] {p : Path α (lift P Q) b}

/-- From one-sided contraction on the exposed edges alone. Neither initial
slope, existence of its limit, nor individual surface weights are inputs. -/
theorem recover_exposed (u : Blocks P Q) (v : Vertices P) (h : Contracts P Q)
    (eq : p.vel = vel P Q)
    (all : ∀ s, ∀ hs : s ∈ I, ∃ c : Chart p s Y, Analytic c hs)
    (bt : ∀ i j, Tendsto (fun s => b s i - b s j) (𝓝[>] 0) (𝓝 0))
    (best : value α P ≤ value α Q) :
    ∀ i j, ‖P i-P j‖^2 = ‖Q i-Q j‖^2 := by
  have pos : 0 < scaleFactor W := by unfold scaleFactor;positivity
  obtain ⟨μ,surf,_,_⟩ := area_exists P 0 (scaleFactor W) v.inj pos
  have init : Tendsto (WinterVariation.slope p) (𝓝[>] 0) (𝓝 (formula (lift P Q) μ)) := by
    have e : lift P Q 0 = P := by funext i;simp [lift]
    apply slope_limit (μ:=μ) _ all bt
    · rwa [e]
    · rw [e];exact v
  exact recover_analytic u eq all init (sign h surf) best

#print axioms sign
#print axioms recover_exposed
end WinterEndpoint
end
end

/- Source file Formal/Lean/WinterEmbedded.lean -/
section
open Set MeasureTheory ProbabilityTheory Filter Topology WinterCells WinterVariation WinterWinner WithLp
open scoped RealInnerProductSpace
noncomputable section
namespace WinterEndpoint
set_option maxHeartbeats 1300000
variable {V E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {P : V → E} {Q : V → F}

def left (F : Type) [NormedAddCommGroup F] (P : V → E) (i : V) := toLp 2 (P i,(0:F))
def right (E : Type) [NormedAddCommGroup E] (Q : V → F) (i : V) := toLp 2 ((0:E),Q i)

def both (P : V → E) (Q : V → F) : Blocks (left F P) (right E Q) where
  proj := {
    toFun := fun x => toLp 2 (x.fst,(0:F))
    map_add' := fun x y => by
      apply WithLp.ofLp_injective
      simp
    map_smul' := fun c x => by
      apply WithLp.ofLp_injective
      simp }
  left := fun i => rfl
  right := fun i => rfl
  orth := fun i j => by simp [left,right,prod_inner_apply]

def both_rev (P : V → E) (Q : V → F) : Blocks (right E Q) (left F P) where
  proj := LinearMap.id - (both P Q).proj
  left := fun i => by simp [(both P Q).right]
  right := fun i => by simp [(both P Q).left]
  orth := fun i j => by rw [real_inner_comm];exact (both P Q).orth j i

omit [InnerProductSpace ℝ E] in
theorem left_dist (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (P : V → E) (i j : V) : ‖left F P i-left F P j‖ = ‖P i-P j‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [prod_norm_sq_eq_of_L2,left]

omit [InnerProductSpace ℝ F] in
theorem right_dist (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : V → F) (i j : V) : ‖right E Q i-right E Q j‖ = ‖Q i-Q j‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [prod_norm_sq_eq_of_L2,right]

theorem left_pair (P : V → E) (i j : V) (x : WithLp 2 (E × F)) :
    strictPair (left F P) 0 i j x ↔ strictPair P 0 i j x.fst := by
  simp [strictPair,left,prod_inner_apply]

theorem right_pair (Q : V → F) (i j : V) (x : WithLp 2 (E × F)) :
    strictPair (right E Q) 0 i j x ↔ strictPair Q 0 i j x.snd := by
  simp [strictPair,right,prod_inner_apply]

variable [Fintype V] [Nonempty V] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem mass_left (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (P : V → E) : mass (left F P) 0 = mass P 0 := by
  funext i
  have he : domain (left F P) 0 i =
      (fun x => ofLp x) ⁻¹' (domain P 0 i ×ˢ (Set.univ : Set F)) := by
    ext x
    simp [domain,WinterWinner.top,left,prod_inner_apply]
  have hof : Measurable (fun x : WithLp 2 (E × F) => ofLp x) :=
    (MeasurableEquiv.toLp 2 (E × F)).symm.measurable
  unfold mass Measure.real
  rw [he, ← Measure.map_apply hof ((meas P 0 i).prod MeasurableSet.univ),
    stdGaussian_pair, Measure.prod_prod,measure_univ,mul_one]

theorem mass_right (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Q : V → F) : mass (right E Q) 0 = mass Q 0 := by
  funext i
  have he : domain (right E Q) 0 i =
      (fun x => ofLp x) ⁻¹' ((Set.univ : Set E) ×ˢ domain Q 0 i) := by
    ext x
    simp [domain,WinterWinner.top,right,prod_inner_apply]
  have hof : Measurable (fun x : WithLp 2 (E × F) => ofLp x) :=
    (MeasurableEquiv.toLp 2 (E × F)).symm.measurable
  unfold mass Measure.real
  rw [he, ← Measure.map_apply hof (MeasurableSet.univ.prod (meas Q 0 i)),
    stdGaussian_pair, Measure.prod_prod,measure_univ,one_mul]

#print axioms mass_left
#print axioms mass_right
#print axioms both
#print axioms left_pair
#print axioms right_pair
end WinterEndpoint
end
end

/- Source file Formal/Lean/WinterConeMass.lean -/
section
open Set MeasureTheory ProbabilityTheory Filter Topology WinterWinner
open scoped RealInnerProductSpace
noncomputable section
namespace WinterEndpoint
set_option maxHeartbeats 850000
variable {W V : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W]
  [Fintype V] [Nonempty V] {P : V → W}

theorem full_support (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W] :
    (stdGaussian W).IsOpenPosMeasure := by
  let e := stdOrthonormalBasis ℝ W
  let : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  rw [stdGaussian_eq_map_pi_orthonormalBasis e]
  have hc : Continuous (fun x : Fin (Module.finrank ℝ W) → ℝ => ∑ i, x i • e i) := by fun_prop
  exact hc.isOpenPosMeasure_map fun y => ⟨fun i => e.repr y i,e.sum_repr y⟩

theorem Vertices.positive (v : Vertices P) (i : V) : 0 < mass P 0 i := by
  let := full_support W
  obtain ⟨x,hx⟩ := v i
  have he : ∀ᶠ y in 𝓝 x, ∀ j, ⟪P j,y⟫ ≤ ⟪P i,y⟫ := by
    apply eventually_all.mpr
    intro j
    by_cases h : j = i
    · simp [h]
    have c (k) : Continuous (fun z : W => ⟪P k,z⟫) := continuous_const.inner continuous_id
    exact (((c j).tendsto x).eventually_lt ((c i).tendsto x) (hx j h)).mono fun _ e => e.le
  have hm : domain P 0 i ∈ 𝓝 x := by
    filter_upwards [he] with y hy
    refine le_antisymm (Finset.le_sup' (fun j => ⟪P j,y⟫ + (0:V → ℝ) j)
      (Finset.mem_univ i)) (Finset.sup'_le _ _ ?_)
    exact fun j _ => by simpa using hy j
  exact ENNReal.toReal_pos ((stdGaussian W).measure_pos_of_mem_nhds hm).ne' (measure_ne_top _ _)

theorem mass_total (inj : Function.Injective P) (b : V → ℝ) : ∑ i, mass P b i = 1 := by
  let g (i : V) := (domain P b i).indicator (1 : W → ℝ)
  have ig (i) : Integrable (g i) (stdGaussian W) :=
    (integrable_const 1).indicator (meas P b i)
  have eq (i) : mass P b i = ∫ x, g i x ∂stdGaussian W :=
    (integral_indicator_one (meas P b i)).symm
  simp_rw [eq]
  rw [←integral_finsetSum _ (fun i _ => ig i)]
  have he : (fun x => ∑ i, g i x) =ᵐ[stdGaussian W] (1 : W → ℝ) := by
    filter_upwards [separated inj b] with x hx
    obtain ⟨i,hi,h⟩ := hx
    rw [Finset.sum_eq_single i]
    · exact indicator_of_mem hi _
    · exact fun j _ ne => indicator_of_notMem (fun t => ne (h j t)) _
    · simp
  rw [integral_congr_ae he]
  simp

#print axioms full_support
#print axioms Vertices.positive
#print axioms mass_total
end WinterEndpoint
end
end

/- Source file Formal/Lean/WinterPolytope.lean -/
section
open Set MeasureTheory Filter Topology WinterCells WinterVariation WinterWinner WithLp
open scoped RealInnerProductSpace
noncomputable section
namespace WinterEndpoint
set_option maxHeartbeats 1350000

variable {V E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {P : V → E} {Q : V → F} {i j : V}

def poly (P : V → E) := convexHull ℝ (range P)

theorem mem_poly (P : V → E) (i : V) : P i ∈ poly P :=
  subset_convexHull ℝ _ (mem_range_self i)

def IsEdge (P : V → E) (i j : V) :=
  i ≠ j ∧ ∃ x : E, ∃ c : ℝ, (∀ y ∈ poly P, ⟪y,x⟫ ≤ c) ∧
    {y ∈ poly P | ⟪y,x⟫ = c} = segment ℝ (P i) (P j)

theorem support_set (S : Set E) (hS : Convex ℝ S) (x : E) (c : ℝ) :
    Convex ℝ {y | ⟪y,x⟫ ≤ c ∧ (⟪y,x⟫ = c → y ∈ S)} := by
  rintro y ⟨hy,sy⟩ z ⟨hz,sz⟩ a b ha hb hab
  simp only [mem_ofPred_eq, inner_add_left,real_inner_smul_left]
  have hs : a*c+b*c=c := by rw [←add_mul,hab,one_mul]
  have u := mul_le_mul_of_nonneg_left hy ha
  have v := mul_le_mul_of_nonneg_left hz hb
  refine ⟨by linarith, fun e => ?_⟩
  rcases ha.eq_or_lt with rfl | pa
  · simp only [zero_add] at hab
    subst b
    simpa using sz (by simpa using e)
  rcases hb.eq_or_lt with rfl | pb
  · simp only [add_zero] at hab
    subst a
    simpa using sy (by simpa using e)
  refine hS (sy ?_) (sz ?_) ha hb hab
  · exact le_antisymm hy (by_contra fun h => by
      linarith [mul_lt_mul_of_pos_left (not_le.mp h) pa])
  · exact le_antisymm hz (by_contra fun h => by
      linarith [mul_lt_mul_of_pos_left (not_le.mp h) pb])

theorem Adjacent.edge (h : Adjacent P i j) : IsEdge P i j := by
  rcases h with ⟨ne,x,h⟩
  simp only [strictPair,Pi.zero_apply,add_zero] at h
  have hsub : poly P ⊆ {y | ⟪y,x⟫ ≤ ⟪P i,x⟫ ∧
      (⟪y,x⟫ = ⟪P i,x⟫ → y ∈ segment ℝ (P i) (P j))} := by
    refine convexHull_min ?_ (support_set _ (convex_segment _ _) _ _)
    rintro _ ⟨k,rfl⟩
    by_cases ki : k = i
    · subst k
      exact ⟨le_rfl,fun _ => left_mem_segment _ _ _⟩
    by_cases kj : k = j
    · subst k
      exact ⟨h.1.symm.le,fun _ => right_mem_segment _ _ _⟩
    exact ⟨(h.2 k ki kj).le,fun e => ((h.2 k ki kj).ne e).elim⟩
  refine ⟨ne,x,⟪P i,x⟫,fun _ hy => (hsub hy).1, Set.Subset.antisymm
    (fun _ hy => (hsub hy.1).2 hy.2) ?_⟩
  intro y hy
  refine ⟨segment_subset_convexHull (mem_range_self i) (mem_range_self j) hy,?_⟩
  rcases hy with ⟨a,b,_,_,hab,rfl⟩
  rw [inner_add_left,real_inner_smul_left, real_inner_smul_left, ←h.1, ←add_mul,hab,one_mul]

theorem IsEdge.adjacent (v : Vertices P) (h : IsEdge P i j) : Adjacent P i j := by
  rcases h with ⟨ne,x,c,upper,face⟩
  have hi := show P i ∈ {y ∈ poly P | ⟪y,x⟫ = c} from by
    rw [face];exact left_mem_segment _ _ _
  have hj := show P j ∈ {y ∈ poly P | ⟪y,x⟫ = c} from by
    rw [face];exact right_mem_segment _ _ _
  refine ⟨ne,x,?_⟩
  simp only [strictPair,Pi.zero_apply,add_zero,hi.2,hj.2,true_and]
  intro k ki kj
  refine lt_of_le_of_ne (upper _ (mem_poly P k)) fun ek => ?_
  have hk : P k ∈ segment ℝ (P i) (P j) := by
    rw [←face]; exact ⟨mem_poly P k,ek⟩
  rcases hk with ⟨a,b,_,_,hab,ab⟩
  apply v.transverse ne ki kj
  refine Submodule.mem_span_singleton.mpr ⟨b,?_⟩
  rw [←ab,show a = 1-b by linarith]
  module

theorem Vertices.left (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (v : Vertices P) : Vertices (WinterEndpoint.left F P) := by
  intro i
  obtain ⟨x,hx⟩ := v i
  exact ⟨toLp 2 (x,(0:F)),fun j h => by
    simpa [WinterEndpoint.left,prod_inner_apply] using hx j h⟩

theorem Vertices.right (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : Vertices Q) : Vertices (WinterEndpoint.right E Q) := by
  intro i
  obtain ⟨y,hy⟩ := w i
  exact ⟨toLp 2 ((0:E),y),fun j h => by
    simpa [WinterEndpoint.right,prod_inner_apply] using hy j h⟩

theorem contracts_left (h : ∀ i j, IsEdge P i j → ‖Q i-Q j‖ ≤ ‖P i-P j‖) :
    Contracts (left F P) (right E Q) := by
  rintro i j ⟨ij,x,hx⟩
  rw [right_dist,left_dist]
  exact h i j (Adjacent.edge ⟨ij,x.fst,(left_pair P i j x).mp hx⟩)

theorem contracts_right (h : ∀ i j, IsEdge Q i j → ‖P i-P j‖ ≤ ‖Q i-Q j‖) :
    Contracts (right E Q) (left F P) := by
  rintro i j ⟨ij,x,hx⟩
  rw [right_dist,left_dist]
  exact h i j (Adjacent.edge ⟨ij,x.snd,(right_pair Q i j x).mp hx⟩)

#print axioms Adjacent.edge
#print axioms IsEdge.adjacent
#print axioms contracts_left
#print axioms contracts_right
end WinterEndpoint
end
end

/- Source file Formal/Lean/WinterHullIsometry.lean -/
section
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace WinterEndpoint
set_option maxHeartbeats 1050000

variable {V E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {P : V → E} {Q : V → F}

def gram (o x y : E × F) :=
  ⟪x.1-o.1,y.1-o.1⟫ = ⟪x.2-o.2,y.2-o.2⟫

theorem gram.swap {o x y : E × F} (h : gram o x y) : gram o y x := by
  unfold gram
  rw [real_inner_comm,real_inner_comm (x.2-o.2)]
  exact h

theorem gram.convex (o y : E × F) : Convex ℝ {x | gram o x y} := by
  intro u hu v hv a b _ _ hab
  have affine {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (x z p : W) :
      a • x + b • z - p = a • (x-p) + b • (z-p) := by
    rw [smul_sub,smul_sub,←add_sub_add_comm,←add_smul,hab,one_smul]
  change gram o u y at hu
  change gram o v y at hv
  change gram o (a • u + b • v) y
  unfold gram at *
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, affine,
    inner_add_left,real_inner_smul_left,hu,hv]

def linked (P : V → E) (Q : V → F) := convexHull ℝ (range (fun i => (P i,Q i)))

theorem linked_dist [Nonempty V] (D : ∀ i j, ‖P i-P j‖ = ‖Q i-Q j‖)
    {x y : E × F} (hx : x ∈ linked P Q) (hy : y ∈ linked P Q) :
    dist x.1 y.1 = dist x.2 y.2 := by
  let k := Classical.arbitrary V
  let o := (P k,Q k)
  have gen (i j) : gram o (P i,Q i) (P j,Q j) := by
    have pe := norm_sub_sq_real (P i-P k) (P j-P k)
    have qe := norm_sub_sq_real (Q i-Q k) (Q j-Q k)
    rw [sub_sub_sub_cancel_right,D,D,D] at pe
    rw [sub_sub_sub_cancel_right] at qe
    change ⟪P i-P k,P j-P k⟫ = ⟪Q i-Q k,Q j-Q k⟫
    linarith
  have both (u v : E × F) (hu : u ∈ linked P Q) (hv : v ∈ linked P Q) : gram o u v := by
    refine convexHull_min ?_ (gram.convex o v) hu
    rintro _ ⟨i,rfl⟩
    apply gram.swap
    refine convexHull_min ?_ (gram.convex o (P i,Q i)) hv
    rintro _ ⟨j,rfl⟩
    exact gen j i
  have hh (u : E × F) (hu : u ∈ linked P Q) : ‖u.1-o.1‖^2 = ‖u.2-o.2‖^2 := by
    rw [←real_inner_self_eq_norm_sq, ←real_inner_self_eq_norm_sq]
    exact both u u hu hu
  rw [dist_eq_norm,dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have pe := norm_sub_sq_real (x.1-o.1) (y.1-o.1)
  have qe := norm_sub_sq_real (x.2-o.2) (y.2-o.2)
  have eq := both x y hx hy
  unfold gram at eq
  rw [sub_sub_sub_cancel_right,hh x hx, hh y hy,eq] at pe
  rw [sub_sub_sub_cancel_right] at qe
  exact pe.trans qe.symm

def pt (P : V → E) (i : V) : poly P := ⟨P i,mem_poly P i⟩

/-- An isometry of the entire convex hulls with the prescribed vertex correspondence.
No full-dimensionality or dimension match of the two ambient spaces is needed. -/
theorem hull_isometry [Nonempty V] (D : ∀ i j, ‖P i-P j‖ = ‖Q i-Q j‖) :
    ∃ T : poly P ≃ᵢ poly Q, ∀ i, T (pt P i) = pt Q i := by
  have hP : (LinearMap.fst ℝ E F) '' (linked P Q) = poly P := by
    unfold linked poly
    rw [LinearMap.image_convexHull,←range_comp]
    rfl
  have hQ : (LinearMap.snd ℝ E F) '' (linked P Q) = poly Q := by
    unfold linked poly
    rw [LinearMap.image_convexHull,←range_comp]
    rfl
  have first : ∀ x : poly P, ∃ y : poly Q, ((x:E),(y:F)) ∈ linked P Q := by
    intro x
    have mem : (x:E) ∈ (LinearMap.fst ℝ E F) '' (linked P Q) := hP.symm ▸ x.property
    obtain ⟨⟨a,b⟩,h,r⟩ := mem
    change a = (x:E) at r
    subst a
    exact ⟨⟨b,hQ ▸ ⟨_,h,rfl⟩⟩,h⟩
  choose T h using first
  have agrees (x : poly P) (y : poly Q) (hc : ((x:E),(y:F)) ∈ linked P Q) : T x = y := by
    apply Subtype.ext
    apply dist_eq_zero.mp
    exact (linked_dist D (h x) hc).symm.trans (dist_self _)
  have surj : Function.Surjective T := by
    intro y
    have mem : (y:F) ∈ (LinearMap.snd ℝ E F) '' (linked P Q) := hQ.symm ▸ y.property
    obtain ⟨⟨a,b⟩,hc,r⟩ := mem
    change b = (y:F) at r
    subst b
    exact ⟨⟨a,hP ▸ ⟨_,hc,rfl⟩⟩,agrees _ y hc⟩
  have iso : Isometry T :=
    Isometry.of_dist_eq fun x y => (linked_dist D (h x) (h y)).symm
  exact ⟨⟨Equiv.ofBijective T ⟨iso.injective,surj⟩,iso⟩,
    fun i => agrees (pt P i) (pt Q i) (subset_convexHull ℝ _ (mem_range_self i))⟩

#print axioms linked_dist
#print axioms hull_isometry
end WinterEndpoint
end
end

/- Source file Formal/Lean/WinterInitial.lean -/
section
open Set MeasureTheory Filter Topology WinterCells WinterVariation WinterWinner WithLp
open scoped RealInnerProductSpace
noncomputable section
namespace WinterEndpoint
set_option maxHeartbeats 1350000

variable {V W Y : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [MeasurableSpace W]
    [BorelSpace W] [FiniteDimensional ℝ W] {P Q : V → W}
    {α : V → ℝ} {b : ℝ → V → ℝ}

theorem anchor (v : Vertices P) (m : mass P 0 = α)
    (p : Path α (lift P Q) b) (i j : V) :
    Tendsto (fun t => b t i-b t j) (𝓝[>] 0) (𝓝 0) := by
  by_cases ij : i = j
  · simp [ij]
  have : Nontrivial W := ⟨P i,P j,v.inj.ne ij⟩
  have ep : lift P Q 0 = P := by funext k; simp [lift]
  obtain ⟨a,ha,inj⟩ := WinterSlice.choose_axis (r:=lift P Q 0) (by rw [ep];exact v.inj)
  have lim (k : V) : Tendsto (fun t => lift P Q t k) (𝓝[>] 0) (𝓝 (lift P Q 0 k)) :=
    (show Continuous (fun t => lift P Q t k) from by unfold lift; fun_prop).continuousWithinAt
  have inside : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ I := Ioo_mem_nhdsGT zero_lt_one
  have fixed : ∀ᶠ t in 𝓝[>] (0:ℝ), mass (lift P Q t) (b t) = mass (lift P Q 0) 0 := by
    filter_upwards [inside] with t ht
    rw [ep,m]
    exact masses (p.distinct t ht) (p.best t ht)
  have H := WinterShift.continuity ha inj (by rw [ep]; exact fun k => (v.positive k).ne')
    lim (inside.mono p.distinct) fixed i j
  simpa only [Pi.zero_apply,sub_zero] using H

def RegularAlong (Y : Type) [MeasurableSpace Y] (α : V → ℝ) (P Q : V → W) :=
  ∀ b (p : Path α (lift P Q) b), p.vel = vel P Q →
    ∀ s, ∀ hs : s ∈ I, ∃ c : Chart p s Y, Analytic c hs

variable [MeasurableSpace Y]

theorem compare_edges (u : Blocks P Q) (v : Vertices P) (m : mass P 0 = α)
    (h : Contracts P Q) (reg : RegularAlong Y α P Q)
    (best : value α P ≤ value α Q) : ∀ i j, ‖P i-P j‖ = ‖Q i-Q j‖ := by
  obtain ⟨b,p,eq⟩ := path_exists (α:=α) u (by rw [←m];exact v.positive)
    (by rw [←m];exact mass_total v.inj _) (fun _ _ hp _ => v.inj hp)
  have D := recover_exposed u v h eq (reg b p eq) (anchor v m p) best
  exact fun i j => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (D i j)

#print axioms anchor
#print axioms compare_edges
end WinterEndpoint
end
end

/- Source file Formal/Lean/WinterPolyRigidity.lean -/
section
open Set MeasureTheory Filter Topology WinterCells WinterVariation WinterWinner WithLp
open scoped RealInnerProductSpace
noncomputable section
namespace WinterEndpoint
set_option maxHeartbeats 1500000

variable {V E F Y Z : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [FiniteDimensional ℝ F]
    [MeasurableSpace Y] [MeasurableSpace Z]
    {P : V → E} {Q : V → F}

/-- Two arbitrary polytopes in possibly different ambient dimensions.
Contraction on the edges of each in the direction of the other suffices.
Only the interior analysis (existence of analytic charts) remains an input. -/
theorem rigidity (v : Vertices P) (w : Vertices Q) (hm : mass P 0 = mass Q 0)
    (pq : ∀ i j, IsEdge P i j → ‖Q i-Q j‖ ≤ ‖P i-P j‖)
    (qp : ∀ i j, IsEdge Q i j → ‖P i-P j‖ ≤ ‖Q i-Q j‖)
    (forward : RegularAlong Y (mass P 0) (left F P) (right E Q))
    (reverse : RegularAlong Z (mass P 0) (right E Q) (left F P)) :
    ∃ T : poly P ≃ᵢ poly Q, ∀ i, T (pt P i) = pt Q i := by
  apply hull_isometry
  rcases le_total (value (mass P 0) (left F P)) (value (mass P 0) (right E Q)) with le|le
  · have D := compare_edges (both P Q) (v.left F) (mass_left F P)
      (contracts_left pq) forward le
    exact fun i j => by simpa only [left_dist,right_dist] using D i j
  · have D := compare_edges (both_rev P Q) (w.right E) ((mass_right E Q).trans hm.symm)
      (contracts_right qp) reverse le
    exact fun i j => by simpa only [left_dist,right_dist] using (D i j).symm

/-- In particular, matching edge graphs, edge lengths and Gaussian masses of
the normal cones imply a labeled isometry of the entire convex hulls,
under the interior chart hypothesis. -/
theorem rigidity_equal (v : Vertices P) (w : Vertices Q) (hm : mass P 0 = mass Q 0)
    (edges : ∀ i j, IsEdge P i j ↔ IsEdge Q i j)
    (len : ∀ i j, IsEdge P i j → ‖P i-P j‖ = ‖Q i-Q j‖)
    (forward : RegularAlong Y (mass P 0) (left F P) (right E Q))
    (reverse : RegularAlong Z (mass P 0) (right E Q) (left F P)) :
    ∃ T : poly P ≃ᵢ poly Q, ∀ i, T (pt P i) = pt Q i :=
  rigidity v w hm (fun i j h => (len i j h).symm.le)
    (fun i j h => (len i j ((edges i j).mpr h)).le) forward reverse

#print axioms rigidity
#print axioms rigidity_equal
end WinterEndpoint
end
end
