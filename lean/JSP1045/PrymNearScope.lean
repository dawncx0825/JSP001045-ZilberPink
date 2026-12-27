import JSP1045.PrymNearRadial
import JSP1045.PrymNearSwitch

/-! Local comparison data collected at a face point. The time
section is recorded separately so its endpoints can be glued. -/
noncomputable section
set_option maxHeartbeats 390000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter Topology
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent FlagGeneration.CurveDetection
open Central Near WholeCover
open scoped unitInterval

variable {K D : Hall} {X : SNC K.A} {ι : Type} {z : ι → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} (Z : MarkedSmoothing X z N) (F : WholeCover Z.W Z.u Z.C)
    (E : Z.Split) {P : InteriorCover Z.W Z.u Z.C}
    (c : SFT.Cart (Sp.map Z.C.star.loc.ψ) P.curve F.curve)
    (o : Hom D Z.C.Y.H) (f : C(D.Pt,(Sp Z.B.A).pt ℂ))

structure TimeAxis where
  b : (Sp (MvPolynomial Z.C.ι Z.J.E)).pt ℂ
  y : Z.C.forget.An b
  a : SectionAt (W := Z.W) y

def onAxis (J : Ribbon Z.C.forget.pt (Near.time Z.C)) (i : I) : Z.TimeAxis :=
  ⟨_,_,slice J i⟩

structure Scope (x : D.Pt) where
  axis : Z.TimeAxis
  center : axis.y.val = Z.C.Y.H.seat (o.pt x)
  A : Corners (F.proj axis.a) (F.exchange axis.a) (Z.deleted F axis.a) (F.singular axis.a)
  g : (total (X := Z.Z.U) E Z.reg).pt (f x) ≃ₜ punct (F.proj axis.a) (Z.deleted F axis.a)
  deck : ∀ v, (g ((switch E Z.reg).an _ v)).val = F.exchange axis.a (g v).val
  ref : ∀ v, Z.Reflects F E (F.above axis.a (g v).val) v.val
  V : Set ℂ
  hv : V ∈ 𝓝 (0:ℂ)
  gain : ∀ᶠ ε : ℝ in 𝓝[>] 0, Nonempty (A.Comparison V ε)

variable {Z F E o f} {x : D.Pt} {zero : o.ψ Z.C.t = 0}
    {J : Ribbon Z.C.forget.pt (Near.time Z.C)} {i : I}

lemma TimeAxis.eq {a b : Z.TimeAxis} (h : ∀ z, (a.a.j z).val = (b.a.j z).val) : a = b := by
  rcases a with ⟨u,y,A⟩
  rcases b with ⟨v,w,B⟩
  change ∀ z, (A.j z).val = (B.j z).val at h
  have hv : u = v := (A.j 0).prop.symm.trans
    ((congrArg Z.C.forget.pt (h 0)).trans (B.j 0).prop)
  subst v
  have e : A.j = B.j := ContinuousMap.ext fun z => Subtype.ext (h z)
  have hy : y = w := A.center.symm.trans ((congrArg (fun j : C(ℂ, Z.C.forget.An u) => j 0) e).trans B.center)
  subst w
  have ab : A = B := by cases A;cases B;cases e;rfl
  rw [ab]

namespace Scope

variable (A : Z.Scope F E o f x) {ε : ℝ} {a : AtRay Z.C o zero x}

def RunsAt (ε : ℝ) (a : AtRay Z.C o zero x) :=
  (∀ j, a.ray.point j = (A.axis.a.j (rayTime ε j)).val.toRingHom) ∧
    ∀ j : I, a.ray.z j = Bank.radial ((j:ℝ) * ε)

lemma runs_iff (e : A.axis = Z.onAxis J i) : A.RunsAt ε a ↔ RadialAt J ε i a.ray := by
  unfold RunsAt
  rw [e]
  rfl

lemma end_time (h : A.RunsAt ε a) :
    (Sp.map Z.C.star.loc.ψ).pt (Z.C.star.U.H.seat (Z.finish a)) = (A.axis.a.j ε).val := by
  have q := (h.1 1).symm.trans a.runs.finish
  rw [show rayTime ε 1 = ε by simp [rayTime]] at q
  rw [← Sp.pt_toRingHom (A.axis.a.j ε).val,q]
  exact Z.C.star.loc.seat _

abbrev Test (ε : ℝ) := A.A.Comparison A.V ε

def Reads (L : A.Test ε) (h : A.RunsAt ε a) (v : P.betti (Z.finish a)) (w : Z.relAt E (f x)) :=
  L.Rel (F.readStar c A.axis.a (A.end_time h) v) (moved E Z.reg (f x) A.g w)

end Scope
end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.TimeAxis.eq
