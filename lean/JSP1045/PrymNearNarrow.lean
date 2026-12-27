import JSP1045.PrymBasicNarrow
import JSP1045.PrymNearRead

/-! At a fixed time section the compact comparison is independent of
which parameter space is used to name its center. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter Topology
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent FlagGeneration.CurveDetection
open Central Near WholeCover Matrix Bank
open scoped unitInterval

variable {K D T : Hall} {X : SNC K.A} {ι : Type} {z : ι → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} {Z : MarkedSmoothing X z N} {F : WholeCover Z.W Z.u Z.C}
    {E : Z.Split} {P : InteriorCover Z.W Z.u Z.C}
    {o : Hom D Z.C.Y.H} {f : C(D.Pt,(Sp Z.B.A).pt ℂ)}
    (g : Pass T D) {x : T.Pt} {s : D.Pt} (es : g.toHom.pt x = s)
    {n : Type} (η : (n → ℚ) ≃ₗ[ℚ] Z.relAt E (f s))

def pulledCoords : (n → ℚ) ≃ₗ[ℚ] Z.relAt E ((f.comp g.pt) x) := by
  subst s
  exact η

lemma forgetB_iff (v : n → ℚ) :
    forgetB ((f.comp g.pt) x) ℚ 1 (glue E Z.reg) (pulledCoords g es η v) = 0 ↔
      forgetB (f s) ℚ 1 (glue E Z.reg) (η v) = 0 := by
  subst s
  rfl

def Scope.narrow (U : Z.Scope F E o f (g.pt x)) :
    Z.Scope F E (o.comp g.toHom) (f.comp g.pt) x :=
  ⟨U.axis,U.center,U.A,U.g,U.deck,U.ref,U.V,U.hv,U.gain⟩

def Scope.widen (U : Z.Scope F E (o.comp g.toHom) (f.comp g.pt) x) :
    Z.Scope F E o f (g.pt x) :=
  ⟨U.axis,U.center,U.A,U.g,U.deck,U.ref,U.V,U.hv,U.gain⟩

variable {o' : Hom T Z.C.Y.H} (e : o' = o.comp g.toHom)
    (zero : o.ψ Z.C.t = 0) {zero' : o'.ψ Z.C.t = 0}
    [Current] {m : Type} [Fintype m] [DecidableEq m]
    {B : ArithmeticSystem 2 Z.C.star.U.H m}
    (c : SFT.Cart (Sp.map Z.C.star.loc.ψ) P.curve F.curve)
    (M : AntiMarking P.curve P.flip B)

lemma narrow_up (a b : AtRay Z.C o' zero' x) :
    (basicPush (b := Z.C.toCurveInduction) zero g e a es).up
      (basicPush (b := Z.C.toCurveInduction) zero g e b es) (.refl _) =
      a.up b (.refl _) := by
  have h := basicPush_up (b := Z.C.toCurveInduction) (z' := zero') zero g e a b es es (.refl _)
  have r := g.toHom.send_dock es es (rfl : x = x)
  rw [Hall.dock_rfl,Hall.dock_rfl] at r
  rw [r] at h
  exact h

theorem observed_narrow (a : AtRay Z.C o' zero' x) (v : m → ℚ_[2]) (w : n → ℚ_[2]) :
    observed c M (pulledCoords g es η) a v w ↔
    observed c M η (basicPush (b := Z.C.toCurveInduction) zero g e a es) v w := by
  subst s o'
  constructor
  · intro h U
    filter_upwards [h (U.narrow g)] with ε read
    intro L b hb
    let b' := basicPull (b := Z.C.toCurveInduction) zero g rfl zero' b (x := x) rfl
    have k := read L b' hb
    have t := narrow_up g (x := x) rfl rfl zero a b'
    rw [← t] at k
    exact k
  · intro h U
    filter_upwards [h (Scope.widen (o := o) (f := f) g U)] with ε read
    intro L b hb
    let b' := basicPush (b := Z.C.toCurveInduction) zero g rfl b (s := g.pt x) rfl
    have k := read L b' hb
    rw [← narrow_up g (x := x) rfl rfl zero a b]
    exact k

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.observed_narrow
#print axioms JSP1045.Prym.MarkedSmoothing.forgetB_iff
