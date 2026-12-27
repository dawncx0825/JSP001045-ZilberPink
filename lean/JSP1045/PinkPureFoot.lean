import JSP1045.PinkGrowthThick
import Mathlib.Tactic.Module

/-! Nested short-vector spaces. The dimension-dependent threshold idea
comes from Sernau, Hermitian/Cusp/Descent. We use the quadratic recursion
of PinkGrowth and only require dilation on the chosen short space itself.
No upper estimate on the dilation of all other vectors is needed. -/

noncomputable section
namespace JSP1045.PinkGrowth
open Module Submodule

variable {E : Type} [LieRing E] [LieAlgebra ℝ E] [FiniteDimensional ℝ E]
  {L : Set E} {p q : E → ℝ} {C u : ℝ} {W : Submodule ℝ E}

def Narrow (L : Set E) (p : E → ℝ) (C u : ℝ) (W : Submodule ℝ E) :=
  W ≤ low (L ∩ (W : Set E)) p (threshold C (finrank ℝ W) * u)

def cut (L : Set E) (p : E → ℝ) (C u : ℝ) :=
  sSup {W : Submodule ℝ E | Narrow L p C u W}

theorem Narrow.le_cut (h : Narrow L p C u W) : W ≤ cut L p C u :=
  le_sSup h

lemma Narrow.transport (h : Narrow L p C u W) (k : ∀ w ∈ W, q w ≤ 2 * p w) :
    Narrow L q C (2*u) W := by
  refine le_trans h (span_mono ?_)
  rintro w ⟨hw,b⟩
  refine ⟨hw,(k w hw.2).trans ?_⟩
  rw [mul_left_comm _ (2:ℝ)]
  exact mul_le_mul_of_nonneg_left b (by norm_num)

theorem narrow_cut (L : Set E) (p : E → ℝ) (hc : 1 ≤ C) (hu : 0 < u) :
    Narrow L p C u (cut L p C u) := by
  unfold Narrow
  apply sSup_le
  intro W h
  change Narrow L p C u W at h
  refine le_trans h (span_mono ?_)
  rintro w ⟨⟨hw,b⟩,m⟩
  exact ⟨⟨hw,h.le_cut b⟩,m.trans (mul_le_mul_of_nonneg_right
    (threshold_mono hc (Submodule.finrank_mono h.le_cut)) hu.le)⟩

lemma low_narrow {r : ℝ} (h : r ≤ threshold C (finrank ℝ (low L p r)) * u) :
    Narrow L p C u (low L p r) := by
  apply span_mono
  rintro w ⟨hw,b⟩
  exact ⟨⟨hw,subset_span (show w ∈ {v | v ∈ L ∧ p v ≤ r} from ⟨hw,b⟩)⟩,b.trans h⟩

theorem cut_gap (L : Set E) (p : E → ℝ) (hc : 1 ≤ C) (hu : 0 < u) :
    ∃ c : ℝ, C ≤ c ∧ c ≤ threshold C (finrank ℝ E) ∧
      cut L p C u = low L p (c * u) ∧ low L p (c * u) = low L p (C^3 * c^2 * u) := by
  let V := cut L p C u
  let c := threshold C (finrank ℝ V)
  have b : V ≤ low L p (c*u) :=
    (narrow_cut L p hc hu).trans (span_mono fun _ h => ⟨h.1.1,h.2⟩)
  have t : low L p (c*u) ≤ V :=
    (low_narrow (C := C) (u := u) (mul_le_mul_of_nonneg_right
      (threshold_mono hc (Submodule.finrank_mono b)) hu.le)).le_cut
  have up : low L p (c*u) ≤ low L p (C^3*c^2*u) :=
    low_mono (mul_le_mul_of_nonneg_right
      (threshold_mono hc (Nat.le_succ (finrank ℝ V))) hu.le)
  refine ⟨c,threshold_mono hc (Nat.zero_le _),threshold_mono hc (Submodule.finrank_le V),
    b.antisymm t,?_⟩
  by_contra ne
  have d := Submodule.finrank_lt_finrank_of_lt ((b.trans up).lt_of_ne fun e =>
    ne ((t.antisymm b).trans e))
  exact ne (up.antisymm ((low_narrow (C := C) (u := u) (mul_le_mul_of_nonneg_right
    (threshold_mono hc (Nat.succ_le_of_lt d)) hu.le)).le_cut.trans b))

theorem cut_abelian (hc : 1 ≤ C) (hu : 0 < u)
    (hp : ∀ x, 0 ≤ p x) (hl : ∀ x ∈ L, ∀ y ∈ L, ⁅x,y⁆ ∈ L)
    (hb : ∀ x y, p ⁅x,y⁆ ≤ C * p x * p y)
    (min : ∀ v ∈ L, v ≠ 0 → u ≤ p v)
    (sp : low L p (C / u) = ⊤)
    (small : C * threshold C (finrank ℝ E)^2 * u < 1) :
    InnerAbelian (cut L p C u) := by
  obtain ⟨c,hc₁,hc₂,t,e⟩ := cut_gap L p hc hu
  rw [t]
  constructor
  · intro v hv w hw
    have h : C * (c*u) * (c*u) < u := by
      have h' : C * c^2 * u < 1 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hc₂ 2)
            (by linarith)) hu.le) small
      nlinarith [mul_lt_mul_of_pos_right h' hu]
    have b := low_bracket hc hp hl hb hv hw
    rw [low_zero h min] at b
    exact b
  · intro v hv w hw x
    have hx : x ∈ low L p (C/u) := sp.symm ▸ Submodule.mem_top
    have b := low_bracket hc hp hl hb hv (low_bracket hc hp hl hb hw hx)
    rw [show C * (c*u) * (C * (c*u) * (C/u)) = C^3 * c^2 * u by field_simp,← e] at b
    exact b

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.cut_gap
#print axioms JSP1045.PinkGrowth.cut_abelian

end

/-! A dilation contracts the full abelian inner ideal containing its
direction. We only need the three nonnegative weights on this ideal,
obtained by two applications of the commutator identity. -/
noncomputable section
namespace JSP1045.PinkGrowth

variable {E : Type} [LieRing E] [LieAlgebra ℝ E] {x e : E}
  {V W : Submodule ℝ E}

structure Axis (x e : E) (V : Submodule ℝ E) : Prop where
  inner : InnerAbelian V
  mem : e ∈ V
  dil : ∀ v ∈ V, ⁅⁅e,x⁆,v⁆ = v

namespace Axis

variable (a : Axis x e V)
include a

lemma normed : ⁅⁅e,x⁆,e⁆ = e := a.dil _ a.mem

lemma exp_two {v : E} (h : ⁅e,v⁆ = 0) :
    ⁅e,⁅e,⁅x,⁅x,v⁆⁆⁆⁆ =
      (2:ℝ) • ⁅⁅e,x⁆,⁅⁅e,x⁆,v⁆⁆ - ⁅⁅e,x⁆,v⁆ := by
  have d : ⁅e,⁅e,x⁆⁆ = -e := by rw [← neg_neg ⁅e,⁅e,x⁆⁆,lie_skew,a.normed]
  have b : ⁅e,⁅x,v⁆⁆ = ⁅⁅e,x⁆,v⁆ := by rw [lie_lie,h,lie_zero,sub_zero]
  have c : ⁅e,⁅⁅e,x⁆,v⁆⁆ = 0 := by
    rw [leibniz_lie,d,neg_lie,h,lie_zero,add_zero,neg_zero]
  rw [leibniz_lie e x ⁅x,v⁆,lie_add,leibniz_lie e ⁅e,x⁆ ⁅x,v⁆,b,
    leibniz_lie e x ⁅⁅e,x⁆,v⁆,c,lie_zero,add_zero,d,neg_lie,b,two_smul]
  abel

lemma decompose (h : V ≤ W) (w : InnerAbelian W) {v} (hv : v ∈ W) :
    ∃ r ∈ W, ∃ s ∈ W, ∃ t ∈ W, v = r+s+t ∧ ⁅⁅e,x⁆,r⁆ = 0 ∧
      ⁅⁅e,x⁆,s⁆ = (1/2 : ℝ) • s ∧ ⁅⁅e,x⁆,t⁆ = t := by
  let H := ⁅e,x⁆
  let u := ⁅H,v⁆
  let t := (2 : ℝ) • ⁅H,u⁆ - u
  have m : t ∈ V := by
    change (2:ℝ) • ⁅⁅e,x⁆,⁅⁅e,x⁆,v⁆⁆ - ⁅⁅e,x⁆,v⁆ ∈ V
    rw [← a.exp_two (w.1 _ (h a.mem) _ hv)]
    exact a.inner.2 _ a.mem _ a.mem ⁅x,⁅x,v⁆⁆
  have l : ⁅H,t⁆ = t := a.dil _ m
  have b : u ∈ W := by
    unfold u H
    rw [← neg_neg ⁅⁅e,x⁆,v⁆,lie_skew]
    exact W.neg_mem (w.2 _ hv _ (h a.mem) x)
  have c := W.smul_mem (2 : ℝ) (W.sub_mem b (h m))
  refine ⟨_, W.sub_mem (W.sub_mem hv c) (h m),_,c,t,h m,?_,?_,?_,l⟩
  · abel
  · change ⁅H,_⁆ = 0
    rw [lie_sub,lie_sub,lie_smul,lie_sub,l]
    change u - (2:ℝ) • (⁅H,u⁆ - t) - t = 0
    unfold t
    module
  · change ⁅H,_⁆ = _
    rw [lie_smul,lie_sub,l]
    unfold t
    module

variable [FiniteDimensional ℝ E]
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {J : E ≃ₗ[ℝ] F}
  {Q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}

omit a in
lemma separate (m : MetricAt x Q) {r s : E} {α β : ℝ}
    (p : ⁅⁅e,x⁆,r⁆ = α • r) (q : ⁅⁅e,x⁆,s⁆ = β • s) (d : α ≠ β) :
    Q r s = 0 := by
  have eq := m.selfAdj e r s
  rw [p,q,map_smul,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul] at eq
  exact (mul_eq_mul_right_iff.mp eq).resolve_left d

omit a in
lemma squares (m : MetricAt x Q) {r s t : E}
    (a : Q r s = 0) (b : Q r t = 0) (c : Q s t = 0) (u v : ℝ) :
    Q (r + u • s + v • t) (r + u • s + v • t) =
      Q r r + u^2 * Q s s + v^2 * Q t t := by
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    m.sym s r,m.sym t r,m.sym t s,a,b,c]
  ring

theorem contracts (m : MetricAt x Q) (qeq : ∀ v, Q v v = ‖J v‖ ^ 2)
    (U : Flow J) (h : V ≤ W) (w : InnerAbelian W) {v} (hv : v ∈ W)
    {d : ℝ} (hd : d ≤ 0) :
    U.run ⁅e,x⁆ d v ∈ W ∧ ‖J (U.run ⁅e,x⁆ d v)‖ ≤ ‖J v‖ := by
  obtain ⟨r,hr,s,hs,t,ht,rfl,p,q,z⟩ := a.decompose h w hv
  have p' : ⁅⁅e,x⁆,r⁆ = (0:ℝ) • r := by rw [p,zero_smul]
  have z' : ⁅⁅e,x⁆,t⁆ = (1:ℝ) • t := by rw [z,one_smul]
  have l := squares m (separate m p' q (by norm_num)) (separate m p' z' (by norm_num))
    (separate m q z' (by norm_num))
  rw [map_add,map_add,U.stationary p,U.scale q,U.scale z']
  refine ⟨W.add_mem (W.add_mem hr (W.smul_mem _ hs)) (W.smul_mem _ ht),?_⟩
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have e : Q (r+s+t) (r+s+t) = Q r r + Q s s + Q t t := by simpa using l 1 1
  rw [← qeq,← qeq,l,e]
  have k (x : E) {z : ℝ} (hz : z ≤ 0) :
      Real.exp z ^ 2 * Q x x ≤ Q x x := by
    rw [qeq]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr hz))
  exact add_le_add (add_le_add le_rfl (k _ (by linarith))) (k _ (by linarith))

end Axis
end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.Axis.decompose
#print axioms JSP1045.PinkGrowth.Axis.contracts

end

/-! Cusp descent, retaining the whole translation. Following the
geometric idea of Sernau's descent, record the nested abelian ideals.
Transport their units by linear functoriality and avoid choosing
maximal systems of polydiscs. -/
noncomputable section
namespace JSP1045.PinkGrowth

variable {E : Type} [LieRing E] [LieAlgebra ℝ E] [FiniteDimensional ℝ E]
section StackSection
variable {x e z : E} {L : Set E} {p q : E → ℝ} {C u : ℝ} {V W : Submodule ℝ E}

inductive Stack (L : Set E) (p : E → ℝ) (C u : ℝ) (x : E) : Submodule ℝ E → E → Prop where
  | empty : Stack L p C u x ⊥ 0
  | add {U W : Submodule ℝ E} {v e : E} {r : ℝ}
      (prev : Stack L p C u x U v) (le : U ≤ W) (small : Narrow L p C u W)
      (axis : Axis x e W) (pos : 0 ≤ r) : Stack L p C u x W (v + r • e)

theorem Stack.mem (s : Stack L p C u x W z) : z ∈ W := by
  induction s with
  | empty => exact Submodule.zero_mem _
  | add a l n w t ih => exact Submodule.add_mem _ (l ih) (Submodule.smul_mem _ _ w.mem)

theorem Stack.narrow (s : Stack L p C u x W z) : Narrow L p C u W := by
  cases s with
  | empty => exact bot_le
  | add _ _ n => exact n

theorem Axis.push (a : Axis x e V) {g : E ≃ₗ⁅ℝ⁆ E}
    {r : ℝ} (nr : r ≠ 0) (d : ∀ w ∈ V, g w = r • w) :
    Axis (g x) (g e) V := by
  refine ⟨a.inner,by rw [d _ a.mem]; exact V.smul_mem _ a.mem,fun v hv => ?_⟩
  have h := congrArg g (a.dil v hv)
  rw [LieEquiv.map_lie,LieEquiv.map_lie,d v hv,lie_smul] at h
  exact smul_right_injective _ nr h

theorem Stack.push (s : Stack L p C u x V z) (g : E ≃ₗ⁅ℝ⁆ E)
    (d : ∀ w ∈ V, g w = (1/2 : ℝ) • w) (k : ∀ w ∈ V, q w ≤ 2 * p w) :
    Stack L q C (2*u) (g x) V z := by
  induction s with
  | empty => exact .empty
  | @add U W v e r prev le small axis pos ih =>
    have b := ih (fun w hw => d _ (le hw)) (fun w hw => k _ (le hw))
    have y := b.add le (small.transport k) (axis.push (by norm_num) d)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) pos)
    rwa [d _ axis.mem,smul_smul,show 2 * r * (1/2 : ℝ) = r by ring] at y

end StackSection
section FoldingSection
variable {X : Type} (L : Set E) (p : X → E → ℝ) (x : X → E) (size : X → ℝ)
  (travel : X → X → E → Prop) (C τ : ℝ)

structure Folding : Prop where
  positive : 0 < τ
  size_pos : ∀ g, 0 < size g
  start : ∀ g, travel g g 0
  move : ∀ g u, 0 < u → u ≤ size g → u < τ →
    let W := cut L (p g) C u
    ∃ (e : E) (h : X) (d : E ≃ₗ⁅ℝ⁆ E),
      Narrow L (p g) C u W ∧ Axis (x g) e W ∧ 2 * u ≤ size h ∧
      d (x g) = x h ∧ (∀ w ∈ W, d w = (1/2 : ℝ) • w) ∧
      (∀ w ∈ W, p h w ≤ 2 * p g w) ∧
      ∀ y v, v ∈ W → travel y g v → travel y h (v + d e)

variable {L p x size travel C τ}

theorem Folding.descend (b : Folding L p x size travel C τ) (y : X) :
    ∃ (h : X) (W : Submodule ℝ E) (z : E),
      τ ≤ size h ∧ travel y h z ∧ Stack L (p h) C τ (x h) W z := by
  have pos := b.positive
  have hx := b.size_pos y
  obtain ⟨n,e⟩ := pow_unbounded_of_one_lt (τ / size y) (by norm_num : (1:ℝ)<2)
  have step (m : ℕ) (g : X) (u : ℝ) (hu : 0 < u) (eq : (2:ℝ)^m * u = τ)
      (lo : u ≤ size g) (V : Submodule ℝ E) (v : E) (a : travel y g v)
      (c : Stack L (p g) C u (x g) V v) :
      ∃ (h : X) (W : Submodule ℝ E) (z : E),
        τ ≤ size h ∧ travel y h z ∧ Stack L (p h) C τ (x h) W z := by
    induction m generalizing g u V v with
    | zero =>
      rw [pow_zero,one_mul] at eq
      subst u
      exact ⟨g,V,v,lo,a,c⟩
    | succ m ih =>
      rw [pow_succ,mul_assoc] at eq
      have l : u < τ := by
        rw [← eq]
        exact lt_of_lt_of_le (show u < 2*u by linarith)
          (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
      obtain ⟨e,h,d,s,r,j,w,t,k,f⟩ := b.move g u hu lo l
      have hv := c.narrow.le_cut
      have z := (c.push d (fun _ h => t _ (hv h)) (fun _ h => k _ (hv h))).add hv
        (s.transport k) (r.push (by norm_num) t) (by norm_num : (0:ℝ) ≤ 1)
      rw [one_smul,w] at z
      exact ih h _ (by positivity) eq j _ _ (f _ _ (hv c.mem) a) z
  have l : τ / 2^n ≤ size y := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact ((div_lt_iff₀ hx).mp e).le
  exact step n y _ (by positivity) (by field_simp) l ⊥ 0 (b.start y) .empty

end FoldingSection
end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.Folding.descend

end

/-! Conjugating short-vector spaces and the retained translation. -/
noncomputable section
namespace JSP1045.PinkGrowth
open Set Module Submodule

variable {E : Type} [LieRing E] [LieAlgebra ℝ E] [FiniteDimensional ℝ E]
  {L M : Set E} {p q : E → ℝ} {C u : ℝ} {W : Submodule ℝ E} {x e : E}

theorem Narrow.map (s : Narrow L p C u W) (d : E ≃ₗ⁅ℝ⁆ E)
    (l : ∀ w ∈ L, d w ∈ M) (eq : ∀ w, p w = q (d w)) :
    Narrow M q C u (W.map d.toLinearEquiv.toLinearMap) := by
  let t := d.toLinearEquiv
  unfold Narrow
  rw [LinearEquiv.finrank_map_eq]
  refine (Submodule.map_mono s).trans ?_
  rw [low,Submodule.map_span]
  refine span_mono ?_
  rintro _ ⟨w,⟨⟨h,k⟩,a⟩,rfl⟩
  exact ⟨⟨l w h,⟨w,k,rfl⟩⟩,(eq w).symm.trans_le a⟩

theorem cut_map (d : E ≃ₗ⁅ℝ⁆ E) (hc : 1 ≤ C) (hu : 0 < u)
    (l : ∀ w, w ∈ L ↔ d w ∈ M) (eq : ∀ w, p w = q (d w)) :
    (cut L p C u).map d.toLinearEquiv.toLinearMap = cut M q C u := by
  apply le_antisymm ((narrow_cut L p hc hu).map d (fun w => (l w).mp) eq).le_cut
  have le := ((narrow_cut M q hc hu).map d.symm
    (fun w h => (l _).mpr (by simpa using h))
    (fun w => (by simpa using (eq (d.symm w)).symm))).le_cut
  intro w h
  exact ⟨d.symm w,le ⟨w,h,rfl⟩,d.apply_symm_apply _⟩

theorem InnerAbelian.map (s : InnerAbelian W) (d : E ≃ₗ⁅ℝ⁆ E) :
    InnerAbelian (W.map d.toLinearEquiv.toLinearMap) := by
  constructor
  · rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
    change ⁅d v,d w⁆ = 0
    rw [← LieEquiv.map_lie,s.1 v hv w hw,map_zero]
  · rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ t
    refine ⟨_,s.2 v hv w hw (d.symm t),?_⟩
    change d _ = ⁅d v,⁅d w,t⁆⁆
    rw [LieEquiv.map_lie,LieEquiv.map_lie,d.apply_symm_apply]

theorem Axis.map (s : Axis x e W) (d : E ≃ₗ⁅ℝ⁆ E) :
    Axis (d x) (d e) (W.map d.toLinearEquiv.toLinearMap) := by
  refine ⟨s.inner.map d,⟨_,s.mem,rfl⟩,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  change ⁅⁅d e,d x⁆,d w⁆ = d w
  rw [← LieEquiv.map_lie,← LieEquiv.map_lie,s.dil _ hw]

theorem Stack.map (s : Stack L p C u x W e) (d : E ≃ₗ⁅ℝ⁆ E)
    (l : ∀ w ∈ L, d w ∈ M) (eq : ∀ w, p w = q (d w)) :
    Stack M q C u (d x) (W.map d.toLinearEquiv.toLinearMap) (d e) := by
  induction s with
  | empty => rw [map_zero,Submodule.map_bot]; exact .empty
  | add _ le sm ax hr ih =>
    rw [map_add,map_smul]
    exact ih.add (Submodule.map_mono le) (sm.map d l eq) (ax.map d) hr

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.Stack.map
