import JSP1045.PrymNearClip
import JSP1045.PrymNearObserved

/-! The tangential lift between radial marks is an ordinary path.
Move both radii down to the common radius used in each local path. -/
noncomputable section
set_option maxHeartbeats 390000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter Topology
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent FlagGeneration.CurveDetection
open Central Near WholeCover Matrix
open scoped unitInterval

variable {K D : Hall} {X : SNC K.A} {ι : Type} {z : ι → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} (Z : MarkedSmoothing X z N) (F : WholeCover Z.W Z.u Z.C)
    (E : Z.Split) {P : InteriorCover Z.W Z.u Z.C}
    (c : SFT.Cart (Sp.map Z.C.star.loc.ψ) P.curve F.curve)
    (o : Hom D Z.C.Y.H) (f : C(D.Pt,(Sp Z.B.A).pt ℂ))

local notation "L₂" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L₂
local notation "Paths" => Path.Homotopic.Quotient

variable {Z F E o f}
    {x y : D.Pt} {zero : o.ψ Z.C.t = 0}
    {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {B : ArithmeticSystem 2 Z.C.star.U.H m}
    (A : Z.Scope F E o f x) (C : Z.Scope F E o f y)
    (η : (n → ℚ) → Z.relAt E (f x))
    (θ : (n → ℚ) → Z.relAt E (f y))
    {a : AtRay Z.C o zero x} {b : AtRay Z.C o zero y}
    {ε : ℝ}

variable [Current] {z₀ : D.Pt} {r : D.Route x y} {s : D.Route y z₀}
  {d : AtRay Z.C o zero z₀}

def Lifts (a : AtRay Z.C o zero x) (b : AtRay Z.C o zero y) (r : D.Route x y) :=
  ∃ q : Path.Homotopic.Quotient (Z.finish a) (Z.finish b), a.up b r = Z.C.star.U.H.sail q

lemma Lifts.trans (h : Lifts a b r) (k : Lifts b d s) : Lifts a d (r.trans s) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  refine ⟨u.trans v,?_⟩
  rw [Hall.sail_trans,← hu,← hv]
  exact (baseEdge Z.C o zero).up_trans a.runs b.runs d.runs _ _

lemma Lifts.left {a' : AtRay Z.C o zero x}
    (h : Lifts a' a (.refl _)) (k : Lifts a' b r) : Lifts a b r := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  have e : (a'.up a (.refl _)).trans (a.up b r) = a'.up b r :=
    ((baseEdge Z.C o zero).up_trans a'.runs a.runs b.runs _ _).symm.trans
      (congrArg (a'.up b) (Site.FPath.refl_trans _))
  have eq : (Z.C.star.U.H.sail u.symm).trans (a'.up a (.refl _)) = .refl _ := by
    erw [hu,← Hall.sail_trans,Path.Homotopic.Quotient.symm_trans,Hall.sail_refl]
  refine ⟨u.symm.trans v,?_⟩
  rw [Hall.sail_trans,← hv,← e,← Site.FPath.trans_assoc,eq,Site.FPath.refl_trans]

lemma Scope.Step.lift {p : Path x y} (h : A.Step C p)
    {δ : ℝ} (ha : A.RunsAt ε a) (hb : C.RunsAt δ b) (ep : 0 < ε) (dp : 0 < δ) :
    Lifts a b (D.sail (.mk p)) := by
  obtain ⟨J,normal,m,n,_⟩ := h
  let l := min ε (min δ (J.δ / 2))
  have pos : 0 < l := lt_min ep (lt_min dp (half_pos J.pos))
  have small : l < J.δ := lt_of_le_of_lt ((min_le_right ..).trans (min_le_right ..))
    (half_lt_self J.pos)
  obtain ⟨a',ha',e,_⟩ := A.shorter ha pos (min_le_left ..)
  obtain ⟨b',hb',f,_⟩ := C.shorter hb pos ((min_le_right ..).trans (min_le_left ..))
  obtain ⟨q,_,eq⟩ := normal.ride zero pos small a' b' ((A.runs_iff m).mp ha') ((C.runs_iff n).mp hb')
  have sa : Lifts a' a (.refl _) := ⟨_,e⟩
  have sb : Lifts b' b (.refl _) := ⟨_,f⟩
  have sq : Lifts a' b' (D.sail (.mk p)) := ⟨.mk q,eq⟩
  exact sa.left ((Site.FPath.trans_refl _ : (D.sail (.mk p)).trans (.refl _) = _) ▸ sq.trans sb)

variable [StiffGeometry] (dim : ∀ x, X.U.π.rdim x = 1)
    (base : ∀ x, Z.pointBase (Z.C.Y.H.seat (o.pt x)) = f x)
include dim base in
theorem radial_lift (zero : o.ψ Z.C.t = 0) :
    ∀ x y : D.Pt, ∀ p : Path.Homotopic.Quotient x y,
      ∀ (A : Z.Scope F E o f x) (C : Z.Scope F E o f y)
        (a : AtRay Z.C o zero x) (b : AtRay Z.C o zero y) {ε δ : ℝ},
      A.RunsAt ε a → C.RunsAt δ b → 0 < ε → 0 < δ → Lifts a b (D.sail p) := by
  have supply {u} (S : Z.Scope F E o f u) :
      ∃ (e : AtRay Z.C o zero u) (r : ℝ), S.RunsAt r e ∧ 0 < r := by
    obtain ⟨r,⟨e,he⟩,hr⟩ := ((S.available dim zero).and eventually_mem_nhdsWithin).exists
    exact ⟨e,r,he,hr⟩
  apply Curves.path_induction
  · intro u v w p q h k A C a b ε δ ha hb ep dp
    obtain ⟨S⟩ := scope_exists dim base F E zero v
    obtain ⟨e,r,he,hr⟩ := supply S
    rw [Hall.sail_trans]
    exact (h A S a e ha he ep hr).trans (k S C e b he hb hr dp)
  intro t
  obtain ⟨U,hU,locality⟩ := local_steps dim base F E zero t
  refine ⟨U,hU,fun x y p hp A C a b ε δ ha hb ep dp => ?_⟩
  obtain ⟨B,D',st⟩ := locality x y p hp
  obtain ⟨e,r,he,hr⟩ := supply B
  obtain ⟨d,t,hd,ht⟩ := supply D'
  have l := Scope.Step.lift A B (Scope.constant dim zero A B) ha he ep hr
  have m := Scope.Step.lift B D' st he hd hr ht
  have r := Scope.Step.lift D' C (Scope.constant dim zero D' C) hd hb ht dp
  have i : D.sail (.mk (Path.refl x)) = .refl _ := D.sail_refl
  have j : D.sail (.mk (Path.refl y)) = .refl _ := D.sail_refl
  have t := (l.trans m).trans r
  rw [i,j,Site.FPath.refl_trans,Site.FPath.trans_refl] at t
  exact t

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.radial_lift
