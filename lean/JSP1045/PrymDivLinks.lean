import JSP1045.PrymDivJoin
import OAI.NumberTheory.Transcendence.MumfordTate.M.FamPencil

/-! Connect critical values by travelling in the universal critical
locus, with a uniform radius for all punctured translates of the path. -/
noncomputable section
set_option maxHeartbeats 110000
namespace JSP1045.Prym.BranchSystem
open AlgebraicGeometry CategoryTheory Scheme Set Filter SFT
open OAI.NumberTheory.Transcendence Analytic MumfordTate.M.Pencil

variable {X : SchFT ℂ} {L : X.X.Line} {s h : X.X.Raw} (W : BranchSystem L s h X.π)

def variation (v : W.ι → ℂ) : Perturbation W.ι (W.away v) where
  g := 0
  h i := (W.inc v).hom.rawMap (W.w i) * ((-W.denom v)⁻¹).val
  reg_g := (W.away v).X.regOn_zero _
  reg_h i := by
    have hu : ((W.inc v).hom.lineMap (L^2)).Reg (W.denom v).val := (W.reg v).pull _
    have hn : ((W.inc v).hom.lineMap (L^2)).Reg (-W.denom v).val := hu.neg
    have hr : (1 : (W.away v).X.Line).Reg
        ((W.inc v).hom.rawMap (W.w i) * ((-W.denom v)⁻¹).val) := by
      simpa only [mul_inv_cancel] using ((W.gen.reg i).pull (W.inc v).hom).mul hn.inv
    exact fun x _ => (hr x).scheme

lemma variation_fiber (u v : W.ι → ℂ) : (W.variation v).fiber u = -W.ratio u v := by
  dsimp only [Perturbation.fiber,variation,ratio,sectionAt]
  rw [zero_add,Hom.linCombo_mul,Hom.rawMap_linCombo' _ _ _ _ _ (W.inc v).over]
  simp only [inv_neg,Units.val_neg,mul_neg]

def openLines (v : W.ι → ℂ) := {w : (W.ι → ℂ) × ℂ | w.1 + w.2 • v ∈ W.good}

lemma joined_bad [Connectivity] [Smooth X.π] [PreirreducibleSpace X.X]
    {u v : W.ι → ℂ} {d : MvPolynomial W.ι ℂ} (hd : MvPolynomial.eval u d ≠ 0)
    {x y : (W.away v).ratPt} (hx : x ∈ W.critical u v) (hy : y ∈ W.critical u v) :
    JoinedIn {w : (W.ι → ℂ) × ℂ | MvPolynomial.eval w.1 d ≠ 0 ∧ w ∉ W.openLines v}
      (u,W.time u v x) (u,W.time u v y) := by
  have : Smooth (W.away v).π := by rw [← (W.inc v).over]; infer_instance
  have : PreirreducibleSpace (W.away v).X :=
    (W.inc v).hom.isOpenEmbedding.preirreducibleSpace
  have hr : (W.away v).Renders (W.variation v).h := W.renders_open (W.inc v) (-W.denom v)⁻¹
  have hj := joined_critical (W.variation v) hr d hd x y
    (by rw [W.variation_fiber]; exact hx) (by rw [W.variation_fiber]; exact hy)
  simp only [variation_fiber] at hj
  apply hj.mono
  rintro ⟨a,t⟩ ⟨ha,z,hz,ht⟩
  dsimp only at ht
  subst t
  exact ⟨ha,W.bad_time (u := a) (v := v) (x := z) hz⟩

end JSP1045.Prym.BranchSystem
#print axioms JSP1045.Prym.BranchSystem.joined_bad
