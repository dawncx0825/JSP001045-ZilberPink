import JSP1045.PrymDivFactor
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Pullback

/-! Naturality of twists under pullback, independent of endpoint choices. -/
noncomputable section
namespace JSP1045.Prym.Factor
open Matrix OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients
variable {H J K : Hall} {n : Type} [Fintype n] [DecidableEq n] (D : Factor H)

lemma send_val (f : Hom J H) {x y : J.Pt} {u v : H.Pt}
    (i : f.pt x = u) (j : f.pt y = v) (r : J.Route x y) :
    D.tr (f.send i j r) = (D.pull f).tr r := by
  subst u v
  rfl

lemma ext {D F : Factor H} (eq : ∀ {x y : H.Pt} (r : H.Route x y), D.tr r = F.tr r) :
    D = F := by
  cases D
  cases F
  congr 1
  funext x y r
  exact eq r

lemma pull_comp (f : Hom J H) (g : Hom K J) : (D.pull f).pull g = D.pull (f.comp g) := by
  apply Factor.ext
  intro a b r
  exact congrArg (D.tr (x := f.pt (g.pt a)) (y := f.pt (g.pt b)))
    (g.comp_send rfl rfl f rfl rfl r).symm

lemma pull_system (f : Pass J H) (X : ArithmeticSystem 2 H n) :
    (D.system X).pull f = (D.pull f.toHom).system (X.pull f) := by
  refine ArithmeticSystem.ext ?_ rfl
  funext a b r
  change scalarPadic n (D.tr (f.sendLift a b r)) * X.tr _ _ _ =
    scalarPadic n ((D.pull f.toHom).tr r) * X.tr _ _ _
  rw [Pass.sendLift,D.send_val]

lemma pull_panel (f : Pass J H) (X : Panel 2 H n) :
    (D.panel X).pull f = (D.pull f.toHom).panel (X.pull f) :=
  Panel.ext (HodgeSystem.ext (D.pull_system _ _) rfl) rfl

lemma pull_coeff (f : Pass J H) (X : Coeff H n) :
    (D.coeff X).pull f = (D.pull f.toHom).coeff (X.pull f) := by
  unfold Coeff.pull coeff
  dsimp only
  rw [D.pull_system]

end JSP1045.Prym.Factor
#print axioms JSP1045.Prym.Factor.pull_coeff
#print axioms JSP1045.Prym.Factor.pull_panel
