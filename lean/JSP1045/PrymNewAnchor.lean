import JSP1045.PrymTowerStar
import JSP1045.PrymGeometric

/-! Move the auxiliary anchor to a point of the smooth chart. The
coefficient ring, the affine deformation, all branch sections and the
entire punctured base are unchanged, including its own marking space. -/
noncomputable section
set_option maxHeartbeats 270000
namespace JSP1045.Prym.Repoint
open AlgebraicGeometry CategoryTheory SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi

variable {H J : Hall}

def space (H : Hall) (x : H.Pt) : Hall := { H with a := x }

def base (f : Hom J H) (x : J.Pt) (y : H.Pt) : Hom (space J x) (space H y) :=
  ⟨f.ψ,f.le,f.comm⟩

def first (f : Hom J H) (x : J.Pt) : Hom (space J x) H :=
  ⟨f.ψ,f.le,f.comm⟩

def lastHom (f : Hom J H) (y : H.Pt) : Hom J (space H y) :=
  ⟨f.ψ,f.le,f.comm⟩

private theorem liftHom {f : Hom J H} (h : f.Anchored) :
    ∃ z : Pass J H, z.toHom = f ∧ z.Pointed := h.exists_pointed

def lifted (f : Hom J H) (x : J.Pt) : Pass (space J x) (space H (f.pt x)) :=
  let h : (base f x (f.pt x)).Anchored := rfl
  let a := liftHom h
  ⟨base f x (f.pt x),a.choose.lift,fun z => (a.choose.loc_lift z).trans
    (congrArg (fun g => Hom.pt g ((space J x).loc z)) a.choose_spec.1)⟩

lemma pointed (f : Hom J H) (x : J.Pt) : (lifted f x).Pointed :=
  (liftHom (f := base f x (f.pt x)) rfl).choose_spec.2

variable {ι : Type} [Finite ι]

def chart (C : FreeBase (hallChart J) ι) (x : J.Pt) : FreeBase (hallChart (space J x)) ι where
  Y := C.Y
  x := lastHom C.x x
  ι := C.ι
  fin := C.fin
  ξ := C.ξ
  t := C.t
  chart := C.chart
  star := C.star
  k := C.k
  independent := C.independent
  dim := C.dim
  reach f h := by
    obtain ⟨o,ho,t,w⟩ := C.reach f h
    exact ⟨first o x,Hom.ext (congrArg (fun f : Hom J J => f.ψ) ho),t,w⟩

variable {T : Scheme.{0}} {π : T ⟶ Sp H.A} {L : T.Line} {s h : T.Raw}
    {W : BranchSystem L s h π} {p : Pass J H} {C : FreeBase (hallChart J) W.ι}

def interior (P : InteriorCover W p C) (x : J.Pt) :
    InteriorCover (K := space H (p.pt x)) (J := space J x) W (lifted p.toHom x) (chart C x) where
  Y := P.Y
  q := P.q
  p := P.p
  pb := P.pb
  D := P.D
  smooth := P.smooth
  proper := P.proper
  finite := P.finite
  flat := P.flat
  surjective := P.surjective
  degree := P.degree

end JSP1045.Prym.Repoint
#print axioms JSP1045.Prym.Repoint.interior
#print axioms JSP1045.Prym.Repoint.pointed
