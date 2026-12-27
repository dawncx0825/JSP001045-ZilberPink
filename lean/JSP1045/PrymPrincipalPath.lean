import JSP1045.PrymSignDrop
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SpreadDescent.GenericPaths

/-! Restricting to a principal open loses no arithmetic loop at a
generic mark. Projective comparison with ambiguity of sign extends
to the entire original hall, hence along arbitrary specializations. -/
noncomputable section
namespace JSP1045.Prym
open Function Matrix OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

variable {H J K : Hall} {f : Pass J H}

theorem principal_loops (hf : f.Principal) {s : J.Mark} (hs : Injective (J.eval s)) :
    Surjective (f.sendLift s s) := by
  intro r
  have hi : Injective (H.loc (f.lift s)) := by
    rw [f.loc_lift]
    exact hs.comp hf.injective
  obtain ⟨σ,h,rfl⟩ := H.via_full hi hi r
  have h' : σ.toRingHom.comp (J.loc s).toRingHom = (J.loc s).toRingHom := by
    obtain ⟨a,ha⟩ := hf
    let := f.ψ.toAlgebra
    have := ha.away
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    rw [f.loc_lift] at h
    exact RingHom.ext h
  refine ⟨J.via σ.toRingHom (x := J.loc s) (y := J.loc s)
    (fun x => DFunLike.congr_fun h' x),?_⟩
  exact f.toHom.send_via _ _ _ _

variable {n : Type} [Fintype n] [DecidableEq n] (X Y : ArithmeticSystem 2 H n)

def AgreeSign (A B : Matrix n n ℚ_[2]) : Prop := A = B ∨ A = -B

theorem extend_sign (hf : f.Principal) {s : J.Mark} (hs : Injective (J.eval s))
    (eq : ∀ r, AgreeSign ((X.pull f).tr s s r).val ((Y.pull f).tr s s r).val)
    (x y : H.Mark) (r : H.Route (H.loc x) (H.loc y)) :
    AgreeSign (X.tr x y r).val (Y.tr x y r).val := by
  let a := f.lift s
  obtain ⟨u,hu⟩ := principal_loops hf hs
    (((H.rope a).symm.trans (H.moor x y r)).trans (H.rope a))
  have v := eq u
  rw [ArithmeticSystem.pull_tr,ArithmeticSystem.pull_tr,hu] at v
  have move (Z : ArithmeticSystem 2 H n) :
      Z.tr a a (((H.rope a).symm.trans (H.moor x y r)).trans (H.rope a)) =
      Z.tr x y r := by
    rw [Z.tr_trans _ H.zero,Z.tr_trans _ H.zero,Z.tr_symm,Z.tr_rope,
      inv_one,one_mul,mul_one]
    exact Z.onAnchor_moor x y r
  rwa [move,move] at v

theorem compare_special (hf : f.Principal) {s : J.Mark} (hs : Injective (J.eval s))
    (eq : ∀ r, AgreeSign ((X.pull f).tr s s r).val ((Y.pull f).tr s s r).val)
    (g : Pass K H) :
    ∃ (D : Hall) (e : Pass D K), e.ψ.Etale ∧ e.ψ.Finite ∧ e.lift D.zero = K.zero ∧
      Surjective e.lift ∧ (X.pull g).pull e = (Y.pull g).pull e := by
  obtain ⟨D,e,et,fin,pt,surj,tr⟩ := sign_cover (X.pull g) (Y.pull g)
    (fun r => extend_sign X Y hf hs eq _ _ (g.sendLift K.zero K.zero r))
  refine ⟨D,e,et,fin,pt,surj,?_⟩
  apply ArithmeticSystem.ext
  · exact funext fun u => funext fun w => funext (tr u w)
  · funext u w a
    have h := tr u w (D.dock a)
    rw [ArithmeticSystem.tr_dock,ArithmeticSystem.tr_dock] at h
    exact Units.map_injective (Matrix.map_injective (algebraMap ℚ ℚ_[2]).injective) h

end JSP1045.Prym
#print axioms JSP1045.Prym.principal_loops
#print axioms JSP1045.Prym.compare_special
