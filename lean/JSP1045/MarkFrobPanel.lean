import JSP1045.MarkFrobBasis
import JSP1045.PanelGauge
import OAI.AlgebraicGeometry.ZilberPink.Period.PlusTate

/-! A single Frobenius test on the original cohomology panel is enough
for the dual panel on every changed affine chart with a Tate summand. -/
noncomputable section
namespace JSP1045.FrobWeight

open Matrix
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
  FlagInterpolation Arith.Local
open OAI.AlgebraicGeometry.ZilberPink Period

variable {n : Type} [Fintype n] [DecidableEq n] {M : MHS n} {F : GL n ℂ} {q : ℝ}
    {H J K : Hall} {V : Panel 2 H n}

local notation "gl" => GeneralLinearGroup.map

lemma Frobenius.move (h : Frobenius q M F) (C : GL n ℚ) :
    Frobenius q (PanelGauge.move M C) ((gl (algebraMap ℚ ℂ) C) * F * (gl (algebraMap ℚ ℂ) C)⁻¹) := by
  let A := gl (algebraMap ℚ ℂ) C
  obtain ⟨U,w,t,b,l,r⟩ := h
  refine ⟨A * U,w,t,?_,?_⟩
  · change push A.val (fun i => M.W (-i)) = push (A.val * U.val) (std (-w))
    rw [push_mul,show (fun i => M.W (-i)) = _ from b]
    rfl
  · change Upper w t ((A*U)⁻¹ * (A*F*A⁻¹) * (A*U)).val ∧ Weil q w ((A*U)⁻¹ * (A*F*A⁻¹) * (A*U)).val
    simp only [_root_.mul_inv_rev,mul_assoc,inv_mul_cancel_left]
    rw [← mul_assoc]
    exact ⟨l,r⟩

def HasFrobenius (V : Panel 2 H n) : Prop :=
  ∀ (s : H.Mark) (E : IntermediateField ℚ ℂ), FiniteDimensional ℚ E →
    ∀ h : ∀ a, H.loc s a ∈ E, ∃ (σ : ℂ ≃ₐ[E] ℂ) (q : ℝ),
      let r := H.via (x := H.loc s) (y := H.loc s) σ.toAlgHom.toRingHom
        (fun a => σ.commutes ⟨_, h a⟩)
      1 < q ∧ ‖stdEmbInt 2 (H.chi 2 r).val‖ ^ 2 = q ^ (-2 : ℤ) ∧
        Frobenius q (V.fiber s) (embed (V.tr s s r))

lemma HasFrobenius.pull (h : HasFrobenius V) (f : Pass J H) : HasFrobenius (V.pull f) := by
  intro s E fd mem
  have mh (a) : H.loc (f.lift s) a ∈ E := by
    rw [f.loc_lift]
    exact mem _
  obtain ⟨σ,q,hq,t,fr⟩ := h (f.lift s) E fd mh
  refine ⟨σ,q,hq,?_,?_⟩
  · erw [← f.chi_sendLift (p := 2) s s, Pass.sendLift, Hom.send_via]
    exact t
  · dsimp only [ArithmeticSystem.pull_tr,Panel.pull,HodgeSystem.pull]
    erw [Pass.sendLift, Hom.send_via]
    exact fr

lemma HasFrobenius.dual (h : HasFrobenius V) : HasFrobenius V.dual := by
  intro s E fd mem
  obtain ⟨σ,q,hq,t,fr⟩ := h s E fd mem
  refine ⟨σ,q,hq,t,?_⟩
  let r := H.via (x := H.loc s) (y := H.loc s) σ.toAlgHom.toRingHom
    (fun a => σ.commutes ⟨_, mem a⟩)
  change Frobenius q (V.fiber s).dual (gl (stdEmb 2) (glDual (V.tr s s r)))
  rw [map_glDual]
  exact fr.dual (ne_of_gt (zero_lt_one.trans hq))

lemma HasFrobenius.move (h : HasFrobenius V) (C : GL n ℚ) (D : GL n H.A) :
    HasFrobenius (PanelGauge.panel V C D) := by
  intro s E fd mem
  obtain ⟨σ,q,hq,t,fr⟩ := h s E fd mem
  refine ⟨σ,q,hq,t,?_⟩
  have e : embed (gl (algebraMap ℚ ℚ_[2]) C) = gl (algebraMap ℚ ℂ) C := by
    change gl ((stdEmb 2).comp (algebraMap ℚ ℚ_[2])) C = _
    rw [show (stdEmb 2).comp (algebraMap ℚ ℚ_[2]) = algebraMap ℚ ℂ from Subsingleton.elim ..]
  dsimp only [PanelGauge.panel,PanelGauge.arithmetic,MulAut.conj_apply]
  rw [map_mul,map_mul,map_inv,e]
  exact fr.move C

lemma HasFrobenius.plus (h : HasFrobenius V) : HasFrobenius (V.sum (.tate _ _ 1)) := by
  intro s E fd mem
  obtain ⟨σ,q,hq,t,fr⟩ := h s E fd mem
  refine ⟨σ,q,hq,t,?_⟩
  let r := H.via (x := H.loc s) (y := H.loc s) σ.toAlgHom.toRingHom
    (fun a => σ.commutes ⟨_, mem a⟩)
  let T := scalarPadic Unit (H.chi 2 r ^ (1 : ℤ))
  have ht : Frobenius q (MHS.step Unit (-1)) (embed T) := by
    refine ⟨1,fun _ => -2,fun _ => 0,BasisFor.step (-1),
      fun i j _ => Or.inl (Subsingleton.elim i j),fun i => ?_⟩
    simp only [T,inv_one,one_mul,mul_one,zpow_one]
    change ‖stdEmbInt 2 ((GeneralLinearGroup.scalar Unit (H.chi 2 r)).val i i)‖ ^ 2 = _
    rw [scalar_val,Matrix.smul_apply,one_apply_eq,smul_eq_mul,mul_one]
    exact t
  change Frobenius q ((V.fiber s).sum (MHS.step Unit (-1))) (gl (stdEmb 2) (glSum (V.tr s s r,T)))
  rw [map_glSum]
  exact fr.sum ht

theorem HasFrobenius.weight {i : FI} {X : AffineSystem i} (h : HasFrobenius X.V) :
    MumfordTate.WeightCondition X := by
  intro s E fd mem e v inv
  obtain ⟨σ,q,hq,_,fr⟩ := h s E fd mem
  rw [pan_fiber]
  exact fr.fixed hq e (fixed_embed e _ v (inv σ))

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.HasFrobenius.weight
#print axioms JSP1045.FrobWeight.HasFrobenius.plus
#print axioms JSP1045.FrobWeight.HasFrobenius.pull
#print axioms JSP1045.FrobWeight.HasFrobenius.move
#print axioms JSP1045.FrobWeight.HasFrobenius.dual
