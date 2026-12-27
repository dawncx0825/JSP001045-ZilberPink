import JSP1045.PrymTowerStar

/-! Re-express the linear system in the pulled-back embedding. We
keep the same index sets, the affine chart and the same total scheme. -/
noncomputable section
set_option maxHeartbeats 330000
namespace JSP1045.Prym.Repoint
open AlgebraicGeometry CategoryTheory SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

variable {H J : Hall} {T : Scheme.{0}} {π : T ⟶ Sp H.A}
    {L M : T.Line} {s h v w : T.Raw} (W : BranchSystem L s h π)

def branches (eq : L = M) (es : s = v) (eh : h = w) : BranchSystem M v w π where
  ι := W.ι
  fin := W.fin
  w := W.w
  gen := eq ▸ W.gen
  c := W.c
  a := W.a
  sq := W.sq.trans (congrArg (· ^ 2) es)
  aux := W.aux.trans eh
  η := W.η
  ind := W.ind
  b := W.b
  basisGen := eq ▸ W.basisGen
  embedding := by subst M; exact W.embedding
  quadratics := W.quadratics

variable {W} {p : Pass J H} {C : FreeBase (hallChart J) W.ι}

def cover (eq : L = M) (es : s = v) (eh : h = w) (P : InteriorCover W p C) :
    InteriorCover (branches W eq es eh) p C where
  Y := P.Y
  q := P.q
  p := P.p
  pb := P.pb
  D := { Y := P.D.Y, p := P.D.p, y := P.D.y,
         universal := by subst M; exact P.D.universal }
  smooth := P.smooth
  proper := P.proper
  finite := P.finite
  flat := P.flat
  surjective := P.surjective
  degree := P.degree

variable {Y : SNC H.A} {I : Type} {z : I → (base (Sp H.A) ⟶ Y.U)}
    {N : ℕ} (m : MarkedPolynomial Y z N)

def polynomial (p : Pass J H) :
    MarkedPolynomial (Y.baseChange (Sp.map p.ψ)) (liftMarks Y z (Sp.map p.ψ)) N where
  ι := m.ι
  fin := m.fin
  D := m.D.pull (Y.bar.cart (Sp.map p.ψ))
  n := m.n
  high := m.high
  pos := m.pos
  P := MvPolynomial.map p.ψ m.P
  Q := MvPolynomial.map p.ψ m.Q
  hp := m.hp.map p.ψ
  hq := m.hq.map p.ψ
  ok := by
    rw [targets_baseChange]
    exact m.D.success_pull _ m.ok

lemma line (p : Pass J H) :
    (Y.bar.cart (Sp.map p.ψ)).hom.lineMap m.L = (polynomial m p).L :=
  map_pow _ _ _

lemma main (p : Pass J H) :
    (Y.bar.cart (Sp.map p.ψ)).hom.rawMap m.s = (polynomial m p).s :=
  (m.D.pull_eval _ m.P).symm

lemma auxiliary (p : Pass J H) :
    (Y.bar.cart (Sp.map p.ψ)).hom.rawMap m.h = (polynomial m p).h :=
  (m.D.pull_eval _ m.Q).symm

end JSP1045.Prym.Repoint
#print axioms JSP1045.Prym.Repoint.cover
#print axioms JSP1045.Prym.Repoint.polynomial
