import JSP1045.PrymNewAnchor
import JSP1045.PrymRepointData
import JSP1045.PrymAntiSystem
import JSP1045.PrymPureFrame

/-! The pointed compact star as a smoothing over the same affine
schemes. The new auxiliary anchors are generic. On the punctured
interior the two marked systems have definitionally the same base. -/
noncomputable section
set_option maxHeartbeats 480000
namespace JSP1045.Prym.NodeOrbit.Star
open AlgebraicGeometry CategoryTheory Function SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open Repoint HallTile

variable {K V : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {e : Pass V F.a.J} (A : Star F e)

abbrev generic := A.S.loc A.s
abbrev genericBase := A.p.pt A.generic
abbrev genericGround := space F.a.J (e.pt A.genericBase)

def smoothing (he : e.Principal) :
    MarkedSmoothing (K := A.genericGround) F.Z (unmarked F.Z) N where
  B := space V A.genericBase
  g := lifted e.toHom A.genericBase
  Z := F.Z.baseChange (Sp.map e.ψ)
  w := liftMarks F.Z (unmarked F.Z) (Sp.map e.ψ)
  a := F.Z.cart (Sp.map e.ψ)
  dg := DenseFinite.principal (by obtain ⟨r,h⟩ := he; exact ⟨r,h.field,h.away⟩)
  pg := pointed e.toHom A.genericBase
  inj := A.inj.comp A.hp.injective
  marks i := i.elim0
  m := polynomial (H := F.a.J) F.m e
  W := branches (H := V) A.W (Repoint.line F.m e) (Repoint.main F.m e) (Repoint.auxiliary F.m e)
  J := space A.S A.generic
  u := lifted A.p.toHom A.generic
  C := chart A.C A.generic
  localize := by obtain ⟨r,h⟩ := A.hp; exact ⟨r,h.field,h.away⟩
  point := pointed A.p.toHom A.generic
  time := A.tm
  cov := Repoint.interior (Repoint.cover (Repoint.line F.m e) (Repoint.main F.m e) (Repoint.auxiliary F.m e) A.cov) A.generic
  leg := (A.C.clock A.tm).choose
  ell := (A.C.clock A.tm).choose_spec.choose
  pull := (A.C.clock A.tm).choose_spec.choose_spec.1
  spec := (A.C.clock A.tm).choose_spec.choose_spec.2.1
  span := (A.C.clock A.tm).choose_spec.choose_spec.2.2

theorem smoothing_system (he : e.Principal) :
    ∃ (k : ℕ) (Y : ArithmeticSystem 2 A.C.star.U.H (Fin k)),
      Nonempty (AntiMarking (A.smoothing he).cov.curve (A.smoothing he).cov.flip Y) ∧
      Y.Integral ∧ Y.BettiIntegral ∧
      MinusAction A.C.star.U.H (A.smoothing he).cov.curve (A.smoothing he).cov.flip Y := by
  let Z := A.smoothing he
  have : Smooth Z.cov.curve.π := Z.cov.smooth
  have : IsProjective Z.cov.curve.π := Z.cov.proj_curve (X := Z.Z.bar)
  exact anti_arithmetic (H := Z.C.star.U.H) Z.cov.curve Z.cov.flip

end JSP1045.Prym.NodeOrbit.Star
#print axioms JSP1045.Prym.NodeOrbit.Star.smoothing
#print axioms JSP1045.Prym.NodeOrbit.Star.smoothing_system
