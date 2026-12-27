import JSP1045.PinkPureRetain
import JSP1045.PinkGrowthLog
import JSP1045.PinkGrowthMatrix

/-! Normalized dilations in the frame at the foot of a tube. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink Pink PurePeriod
open OAI.NumberTheory.Transcendence Groups Matrix Set Module NormedSpace Filter Topology
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Matrix.Norms.Operator

variable {G : QGrp} {h : Hodge G} (A : AtHodge h)
    {W V : Submodule ℝ (RealLie G)} {e : RealLie G} {t : ℝ}

def bend (e : RealLie G) (t : ℝ) : G.pts ℝ :=
  ⟨_,G.steam_clear.ex (G.clear.smul_mem (Real.log (1+t)) (⁅e,A.x⁆ : RealLie G).property)⟩

lemma bend_warm (e : RealLie G) (t : ℝ) :
    (bend A e t).val ∈ warm (G.pts ℝ) :=
  G.steam_clear.heated.ex (G.clear.smul_mem (Real.log (1+t)) (⁅e,A.x⁆ : RealLie G).property)

lemma bend_action (e : RealLie G) (t : ℝ) (v : RealLie G) :
    move (bend A e t) v = (adjointFlow A.J).run ⁅e,A.x⁆ (-Real.log (1+t)) v := by
  apply Subtype.ext
  change G.ad (G.ex (Real.log (1+t) • (⁅e,A.x⁆).val))⁻¹ v.val =
    G.ad (G.ex (-Real.log (1+t) • (⁅e,A.x⁆).val)) v.val
  rw [neg_smul,G.ex_neg]

lemma bend_dil (a : Axis A.x e V) (p : 0 ≤ t) {v} (hv : v ∈ V) :
    move (bend A e t) v = (1+t)⁻¹ • v := by
  rw [bend_action,(adjointFlow A.J).scale (a := 1) (by rw [a.dil _ hv,one_smul]),
    one_mul,Real.exp_neg,Real.exp_log (by positivity)]

lemma bend_con (a : Axis A.x e V) (p : 0 ≤ t) (l : V ≤ W) (w : InnerAbelian W)
    {v} (hv : v ∈ W) :
    move (bend A e t) v ∈ W ∧ ‖A.J (move (bend A e t) v)‖ ≤ ‖A.J v‖ := by
  rw [bend_action]
  exact a.contracts A.metric A.square (adjointFlow A.J) l w hv
    (neg_nonpos.mpr (Real.log_nonneg (by linarith)))

lemma bend_go (a : Axis A.x e V) (p : 0 ≤ t) :
    ∃ k ∈ h.dawn, (bend A e t).val = G.ex (Complex.I • (t • e.val)) * k := by
  let H := (⁅e,A.x⁆).val
  let d : ℂ := Real.log (1+t)
  refine ⟨G.ex (d • (H - Complex.I • e.val)),h.ex_dawn (h.day.smul_mem _ (A.day _)),?_⟩
  change G.ex (Real.log (1+t) • H) = _
  rw [← Complex.coe_smul,factor_ex (show ⁅H,e.val⁆ = e.val from congrArg Subtype.val a.normed),
    ← Complex.ofReal_exp,Real.exp_log (by positivity),Complex.ofReal_add,
    Complex.ofReal_one,add_sub_cancel_left,← Complex.coe_smul,smul_smul]
  
lemma move_prod (g y : G.pts ℝ) (v : RealLie G) : move (g*y) v = move y (move g v) := by
  apply Subtype.ext
  change G.ad (g.val*y.val)⁻¹ v.val = G.ad y.val⁻¹ (G.ad g.val⁻¹ v.val)
  rw [_root_.mul_inv_rev,map_mul,Module.End.mul_apply]

lemma after_bend (a : Axis A.x e V) (p : 0 ≤ t) {v} (hv : v ∈ V) :
    (bend A e t).val * G.ex (Complex.I • (((1+t)⁻¹:ℝ) • v.val)) =
      G.ex (Complex.I • v.val) * (bend A e t).val := by
  have r : G.ad (bend A e t).val⁻¹ v.val = (1+t)⁻¹ • v.val :=
    congrArg Subtype.val (bend_dil A a p hv)
  rw [← r,← map_smul,G.ex_ad,inv_inv,← mul_assoc,mul_inv_cancel_left]

variable {X : Type} {U : Set X} {β : X → ℝ}

lemma soft_exp_log [Nonempty G.n] {H : X → G.lie} {r : X → ℝ} {B : ℝ}
    (p : ∀ x∈U, 0 ≤ r x) (s : Soft (principal U) β r)
    (d : ∀ x∈U, ‖(H x).val‖ ≤ B) :
    Soft (principal U) β (fun x => G.mat (G.ex (Real.log (1+r x) • H x))) := by
  obtain ⟨n,hn⟩ := exists_nat_ge B
  apply (((Soft.const (1:ℝ)).add s).pow n).of_le
  refine eventually_principal.mpr fun x hx => ?_
  have q : 1 ≤ 1+r x := le_add_of_nonneg_right (p x hx)
  change ‖exp (Real.log (1+r x) • (H x).val)‖ ≤ (1+r x)^n
  apply (exp_estimate _).trans
  rw [norm_smul,Real.norm_of_nonneg (Real.log_nonneg q),
    ← Real.exp_log (zero_lt_one.trans_le q),← Real.exp_nat_mul,Real.log_exp]
  exact Real.exp_le_exp.mpr (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((d x hx).trans hn) (Real.log_nonneg q))

structure Moderate (U : Set X) (β : X → ℝ) (g : X → G.pts ℝ) : Prop where
  left : Soft (principal U) β (fun x => G.mat (g x).val)
  right : Soft (principal U) β (fun x => G.mat (g x).val⁻¹)


lemma Moderate.one : Moderate U β (fun _ => (1 : G.pts ℝ)) :=
  ⟨.const _,.const _⟩

lemma Moderate.prod {a b : X → G.pts ℝ} (ha : Moderate U β a) (hb : Moderate U β b) :
    Moderate U β (fun x => a x * b x) where
  left := (ha.left.matmul hb.left).congr (.of_forall fun _ => (G.mat_mul ..).symm)
  right := (hb.right.matmul ha.right).congr (.of_forall fun x => by
    dsimp only
    rw [Subgroup.coe_mul,_root_.mul_inv_rev,G.mat_mul])

lemma bend_moderate [Nonempty G.n] {d : X → RealLie G} {r : X → ℝ}
    (p : ∀ x∈U, 0 ≤ r x) (s : Soft (principal U) β r)
    (d' : ∀ x∈U, ‖A.J (d x)‖ ≤ 2 * ‖A.J A.x‖) :
    Moderate U β (fun x => bend A (d x) (r x)) := by
  obtain ⟨B,hb,b,m⟩ := A.bound
  let H (x) := (⁅d x,A.x⁆).val
  let C := B * (B * (2*‖A.J A.x‖) * ‖A.J A.x‖)
  have he (x) (hx : x ∈ U) : ‖(H x).val‖ ≤ C :=
    (m ⁅d x,A.x⁆).trans (mul_le_mul_of_nonneg_left ((b (d x) A.x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (d' x hx) hb)
        (norm_nonneg _))) hb)
  refine ⟨soft_exp_log (H := H) p s he,?_⟩
  have hn (x) (hx : x ∈ U) : ‖(-H x).val‖ ≤ C := by
    change ‖-(H x).val‖ ≤ _
    rw [norm_neg]
    exact he x hx
  refine (soft_exp_log (H := fun x => -H x) p s hn).congr (.of_forall fun x => ?_)
  dsimp only
  rw [smul_neg,G.ex_neg]
  rfl

lemma realLie_cont [TopologicalSpace X] {d : X → RealLie G}
    (c : ContinuousOn (fun x => A.J (d x)) U) :
    ContinuousOn (fun x => (d x).val) U := by
  let M := ((matR G).comp A.J.symm.toLinearMap).toContinuousLinearMap
  apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
  refine (M.continuous.comp_continuousOn c).congr ?_
  intro x hx
  change _ = matR G (A.J.symm (A.J (d x)))
  rw [A.J.symm_apply_apply]
  rfl

lemma bend_cont [TopologicalSpace X] {d : X → RealLie G} {r : X → ℝ}
    (p : ∀ x∈U, 0 ≤ r x) (c : ContinuousOn r U)
    (e : ContinuousOn (fun x => A.J (d x)) U) :
    ContinuousOn (fun x => bend A (d x) (r x)) U := by
  have k : ContinuousOn (fun x => (⁅d x,A.x⁆).val) U := by
    let f := (LieAlgebra.ad ℝ (RealLie G) A.x)
    let l := (A.J.toLinearMap.comp (f.comp A.J.symm.toLinearMap)).toContinuousLinearMap
    apply realLie_cont A
    refine (l.continuous.comp_continuousOn e).neg.congr ?_
    intro x _
    change A.J ⁅d x,A.x⁆ = - A.J ⁅A.x,A.J.symm (A.J (d x))⁆
    rw [A.J.symm_apply_apply,← map_neg,lie_skew]
  have l : ContinuousOn (fun x => Real.log (1+r x)) U :=
    (continuousOn_const.add c).log fun x hx =>
      show 1 + r x ≠ 0 from ne_of_gt (by linarith [p x hx])
  have d' : ContinuousOn (fun x => Real.log (1+r x) • (⁅d x,A.x⁆).val) U := by
    simp_rw [← Complex.coe_smul]
    exact (Complex.continuous_ofReal.comp_continuousOn l).smul k
  apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
  exact G.continuous_ex.comp_continuousOn d'

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.after_bend
#print axioms JSP1045.PinkGrowth.bend_moderate
#print axioms JSP1045.PinkGrowth.bend_cont

end

/-! Positive combinations of a nested family of directions. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink Pink PurePeriod
open OAI.NumberTheory.Transcendence Groups Matrix Set Module Filter Topology
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Matrix.Norms.Operator

variable {G : QGrp} {h : Hodge G} (A : AtHodge h)
    {X I : Type} [TopologicalSpace X] {U : Set X} {β : X → ℝ} {R : X → X → Prop}
    {e v : I → X → RealLie G} {W : I → X → Submodule ℝ (RealLie G)}
    {t : I → X → ℝ} {δ : ℝ}

def Fixed (U : Set X) (R : X → X → Prop) {Y : Type} (f : X → Y) :=
  ∀ x ∈ U, ∀ y, R x y → f y = f x

lemma chain_top (T : Finset I) (ht : T.Nonempty)
    (chain : ∀ i j, (∀ x∈U, W i x ≤ W j x) ∨ (∀ x∈U, W j x ≤ W i x)) :
    ∃ i ∈ T, ∀ j∈T, ∀ x∈U, W j x ≤ W i x := by
  classical
  induction T using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty ht)
  | @insert i T hi ih =>
    rcases T.eq_empty_or_nonempty with rfl|n
    · simp
    obtain ⟨j,hj,a⟩ := ih n
    rcases chain i j with c|c
    · refine ⟨j,Finset.mem_insert_of_mem hj,?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with h|h
      · exact h ▸ c
      exact a _ h
    refine ⟨i,Finset.mem_insert_self ..,?_⟩
    intro k hk x hx
    rcases Finset.mem_insert.mp hk with h|h
    · exact h ▸ le_rfl
    exact (a _ h _ hx).trans (c x hx)

def Center (t : I → X → ℝ) (e : I → X → RealLie G) (T : Finset I) (x : X) :=
  ∑ i ∈ T, t i x • e i x

def Ordered (U : Set X) (W : I → X → Submodule ℝ (RealLie G)) :=
  ∀ i j, (∀ x∈U, W i x ≤ W j x) ∨ (∀ x∈U, W j x ≤ W i x)

structure Steps (A : AtHodge h) (U : Set X) (β : X → ℝ) (R : X → X → Prop)
    (W : I → X → Submodule ℝ (RealLie G)) (δ : ℝ)
    (t : I → X → ℝ) (e v : I → X → RealLie G) : Prop where
  ce : ∀ i, ContinuousOn (fun x => A.J (e i x)) U
  ct : ∀ i, ContinuousOn (t i) U
  se : ∀ i, Fixed U R (e i)
  st : ∀ i, Fixed U R (t i)
  order : Ordered U W
  soft : ∀ i, Soft (principal U) β (t i)
  pos : ∀ i, ∀ x∈U, 0 ≤ t i x
  axis : ∀ i, ∀ x∈U, Axis A.x (e i x) (W i x)
  bd : ∀ i, ∀ x∈U, ‖A.J (e i x)‖ ≤ 2 * ‖A.J A.x‖
  mem : ∀ i, ∀ x∈U, v i x ∈ W i x
  err : ∀ i, ∀ x∈U, ‖A.J (v i x)‖ ≤ (1 + t i x) * δ
  dp : 0 ≤ δ

variable {A} (B : Steps A U β R W δ t e v)

include B in
lemma Steps.lower (i : I) :
    Steps A U β R W δ (fun j x => (1+t i x)⁻¹*t j x)
      e (fun j x => (1+t i x)⁻¹ • v j x) := by
  have p (x) (hx : x ∈ U) : 0 < 1+t i x := by linarith [B.pos i x hx]
  have l (x) (hx : x ∈ U) : (1+t i x)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (le_add_of_nonneg_right (B.pos i x hx))
  refine ⟨B.ce,fun j => ((continuousOn_const.add (B.ct i)).inv₀
    (fun x hx => (p x hx).ne')).mul (B.ct j),B.se,?_,B.order,?_,?_,B.axis,B.bd,?_,?_,B.dp⟩
  · intro j x hx y r
    dsimp only
    rw [B.st i x hx y r,B.st j x hx y r]
  · intro j
    apply (B.soft j).mono_norm
    refine eventually_principal.mpr fun x hx => ?_
    rw [norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr (p x hx).le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (l x hx)
  · exact fun j x hx => mul_nonneg (inv_nonneg.mpr (p x hx).le) (B.pos j x hx)
  · exact fun j x hx => (W j x).smul_mem _ (B.mem j x hx)
  · intro j x hx
    rw [map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (p x hx).le)]
    refine (mul_le_mul_of_nonneg_left (B.err j x hx) (inv_nonneg.mpr (p x hx).le)).trans ?_
    rw [← mul_assoc,mul_add,mul_one]
    exact mul_le_mul_of_nonneg_right (add_le_add_left (l x hx) _) B.dp

structure ProductAt (A : AtHodge h) (W : I → X → Submodule ℝ (RealLie G))
    (δ : ℝ) (t : I → X → ℝ) (e v : I → X → RealLie G)
    (T : Finset I) (x : X) (u : G.pts ℝ) : Prop where
  warm : u.val ∈ Pink.warm (G.pts ℝ)
  congr : ∃ k ∈ h.dawn, u.val = G.ex (Complex.I • (Center t e T x).val) * k
  con : ∀ (V : Submodule ℝ (RealLie G)), InnerAbelian V → (∀ j∈T, W j x ≤ V) →
    ∀ w ∈ V, move u w ∈ V ∧ ‖A.J (move u w)‖ ≤ ‖A.J w‖
  err : ‖A.J (move u (∑ i∈T, v i x))‖ ≤ T.card * δ

lemma move_one (u : RealLie G) : move 1 u = u := by
  apply Subtype.ext
  change G.ad (1⁻¹) u.val = _
  rw [inv_one,map_one,Module.End.one_apply]

lemma ex_i_sum {u v : RealLie G} (e : ⁅u,v⁆ = 0) :
    G.ex (Complex.I • (u+v : RealLie G).val) =
      G.ex (Complex.I • u.val) * G.ex (Complex.I • v.val) := by
  have b : Commute u.val.val v.val.val := sub_eq_zero.mp
    (show u.val.val * v.val.val - v.val.val * u.val.val = 0 from
      congrArg (fun z : RealLie G => z.val.val) e)
  change G.ex (Complex.I • (u.val+v.val)) = _
  rw [smul_add,G.ex_add _ _ ((b.smul_left Complex.I).smul_right Complex.I)]

include B in
lemma Steps.enlarge [DecidableEq I] {T : Finset I} {i : I} (hi : i ∉ T)
    (top : ∀ j∈T, ∀ x∈U, W j x ≤ W i x) (x : X) (hx : x∈U) (u : G.pts ℝ)
    (z : ProductAt A W δ (fun j x => (1+t i x)⁻¹*t j x) e
      (fun j x => (1+t i x)⁻¹ • v j x) T x u) :
    ProductAt A W δ t e v (insert i T) x (bend A (e i x) (t i x) * u) := by
  have ax := B.axis i x hx
  have p := B.pos i x hx
  have f : Center t e T x ∈ W i x :=
    (W i x).sum_mem fun j hj =>
      (W i x).smul_mem _ (top _ hj _ hx (B.axis j x hx).mem)
  have g : ∑ j∈T, v j x ∈ W i x :=
    (W i x).sum_mem fun j hj => top _ hj _ hx (B.mem j x hx)
  refine ⟨mul_mem (bend_warm _ _ _) z.warm,?_,?_,?_⟩
  · obtain ⟨k,hk,e₀⟩ := z.congr
    obtain ⟨l,hl,d⟩ := bend_go A ax p
    have e₁ : Center (fun j x => (1+t i x)⁻¹*t j x) e T x =
        (1+t i x)⁻¹ • Center t e T x := by
      simp only [Center,Finset.smul_sum,mul_smul]
    have e₂ : Center t e (insert i T) x = Center t e T x + t i x • e i x := by
      rw [Center,Finset.sum_insert hi,add_comm]; rfl
    refine ⟨l*k,mul_mem hl hk,?_⟩
    rw [Subgroup.coe_mul,e₀,e₁,← mul_assoc,show (((1+t i x)⁻¹ • Center t e T x) : RealLie G).val = (1+t i x)⁻¹ • (Center t e T x).val from rfl,after_bend A ax p f,d,e₂,
      ex_i_sum (ax.inner.1 _ f _ ((W i x).smul_mem _ ax.mem))]
    change _ = G.ex _ * G.ex (Complex.I • (t i x • (e i x).val)) * (l*k)
    simp only [mul_assoc]
  · intro V w sub a ha
    have q := bend_con A ax p (sub i (Finset.mem_insert_self ..)) w ha
    have b := z.con V w (fun _ hj => sub _ (Finset.mem_insert_of_mem hj)) _ q.1
    rw [move_prod]
    exact ⟨b.1,b.2.trans q.2⟩
  · rw [Finset.sum_insert hi,move_prod,map_add,map_add,map_add,bend_dil A ax p g,
      Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ δ]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have b := z.con _ ax.inner (fun _ hj => top _ hj _ hx) _
        (bend_con A ax p le_rfl ax.inner (B.mem i x hx)).1
      refine b.2.trans ?_
      have pos : 0 < 1+t i x := by linarith
      rw [bend_dil A ax p (B.mem i x hx),map_smul,norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr pos.le),inv_mul_le_iff₀ pos]
      exact B.err i x hx
    · rw [Finset.smul_sum]
      exact z.err

include B in
theorem Steps.product [Nonempty G.n] (T : Finset I) :
    ∃ w : X → G.pts ℝ, ContinuousOn w U ∧ Fixed U R w ∧ Moderate U β w ∧
      ∀ x∈U, ProductAt A W δ t e v T x (w x) := by
  classical
  induction T using Finset.strongInductionOn generalizing t v with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | ht
    · refine ⟨fun _ => 1,continuousOn_const,fun _ _ _ _ => rfl,.one,fun x _ =>
        ⟨one_mem _,⟨1,one_mem _,by simp [Center]⟩,?_,by simp⟩⟩
      intro V _ _ w hw
      rw [move_one]
      exact ⟨hw,le_rfl⟩
    obtain ⟨i,hi,top⟩ := chain_top T ht B.order
    obtain ⟨w,c,d,s,z⟩ := ih (T.erase i) (Finset.erase_ssubset hi) (B.lower i)
    refine ⟨fun x => bend A (e i x) (t i x) * w x,
      (bend_cont A (B.pos i) (B.ct i) (B.ce i)).mul c,?_,
      (bend_moderate A (B.pos i) (B.soft i) (B.bd i)).prod s,?_⟩
    · intro x hx y r
      dsimp only
      rw [B.se i x hx y r,B.st i x hx y r,d x hx y r]
    · intro x hx
      have u := B.enlarge (Finset.notMem_erase i T)
        (fun _ hj => top _ (Finset.mem_of_mem_erase hj)) x hx _ (z x hx)
      rw [Finset.insert_erase hi] at u
      exact u

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.Steps.product
