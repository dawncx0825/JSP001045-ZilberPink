import JSP1045.PrymDivRayCut
import OAI.AlgebraicGeometry.ZilberPink.Tangent.Pullback

/-! An interval of rays with the same time profile carries the
tangential path to the ordinary path of their endpoints. -/
noncomputable section
namespace JSP1045.Prym.Bank
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open scoped unitInterval

variable {D U : Hall} {e : Edge D.A U.A} {x y : D.Pt} {u v : U.Pt}
    {a b : Ray e.A}

theorem sweep [Current] (p : Path x y) (q : Path u v)
    (h : e.Runs a x.toRingHom u.toRingHom) (k : e.Runs b y.toRingHom v.toRingHom)
    (m : I × I → e.A →+* ℂ) (cm : Continuous m)
    (m0 : ∀ j, m (0,j) = a.point j) (m1 : ∀ j, m (1,j) = b.point j)
    (start : ∀ i, m (i,0) = (p i).toRingHom.comp e.base)
    (finish : ∀ i, m (i,1) = (q i).toRingHom.comp e.loc)
    (profile : ∀ i j, m (i,j) e.t = a.point j e.t) (arg : a.z = b.z) :
    e.up h k (D.sail (.mk p)) = U.sail (.mk q) := by
  let r (i : I) : Ray e.A := ⟨fun j => m (i,j),a.z⟩
  have h0 : r 0 = a := Ray.ext (funext m0) rfl
  have h1 : r 1 = b := Ray.ext (funext m1) arg
  have fam : e.Family r := by
    refine ⟨cm,h.arg.comp continuous_snd.continuousOn ?_⟩
    intro w hw
    exact fun n => hw ((profile _ _).trans n)
  apply e.up_hall_sail h k p q r h0 h1 _ fam
  intro i
  have ct : Continuous (fun j : I => (i,j)) := continuous_const.prodMk continuous_id
  refine ⟨start i,finish i,cm.comp ct,fam.arg.comp ct.continuousOn fun _ m => m,?_⟩
  intro j ne
  exact (h.exp j (fun n => ne ((profile _ _).trans n))).trans (profile i j).symm

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.sweep
