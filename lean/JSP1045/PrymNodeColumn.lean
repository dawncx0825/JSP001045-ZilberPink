import JSP1045.PrymNodeExpansion
import JSP1045.PrymDivWritten

/-! One side of the two-open representative. Both choices have the
same shape, regardless of their behaviour at the marked divisor. -/
noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.NumberTheory.Transcendence LogFam LogSch
variable {K R : Type} [Field K] [CommRing R] {P : SNC K}
    {L : P.bar.X.Line} {U V : Opens P.bar.X} {s h : P.bar.X.Raw}
    {ι : Type} [Fintype ι] {v : ι → P.bar.X.Raw}
    {X Y : SchFT R} {φ : K →+* R} {q : SFT.Cart (Sp.map φ) X P.bar}
    {t : R} {c : ι → R} {p : Y ⟶ X} {y : Y.X.Raw}

structure LocalColumn (P : SNC K) (L : P.bar.X.Line) (s : P.bar.X.Raw) (U : Opens P.bar.X)
    (q : SFT.Cart (Sp.map φ) X P.bar) (t : R) (c : ι → R) (p : Y ⟶ X)
    (y : Y.X.Raw) (m : (omega Y).Raw) (l : (logOmega P).Raw) where
  A : (omega P.bar).Raw
  H : (omega P.bar).Raw
  B : ι → (omega P.bar).Raw
  leading : (omega P.bar).TwRegOn L U A
  first : (omega P.bar).TwRegOn L U H
  second : ∀ i, (omega P.bar).TwRegOn L U (B i)
  log : (logOmega P).RegOn U l
  residue : ∀ x, poleMap P x (A x) = s x • l x
  equation : y • m = (differential p).rawMap (pencilForm (P := P) (X := X) q.over t c A H B)
  regular : (omega Y).RegOn (p.hom ⁻¹ᵁ (q.hom ⁻¹ᵁ U)) m

variable {w : CechPair P U V} {E : Repaired w L s h v}
    (z : Written q t c p y E)

def Written.leftColumn : LocalColumn P L s U q t c p y z.left w.l :=
  ⟨E.d.l,E.a.l,fun i => (E.b i).l,E.d.left,E.a.left,
    fun i => (E.b i).left,w.left,E.left,z.eq_left,z.patch.l.regular⟩

def Written.rightColumn : LocalColumn P L s V q t c p y z.right w.r :=
  ⟨E.d.r,E.a.r,fun i => (E.b i).r,E.d.right,E.a.right,
    fun i => (E.b i).right,w.right,E.right,z.eq_right,z.patch.r.regular⟩

theorem LocalColumn.expand {m : (omega Y).Raw} {l : (logOmega P).Raw}
    (D : LocalColumn P L s U q t c p y m l) (dim : ∀ x, P.U.π.rdim x = 1)
    {x : P.bar.X} (hx : x ∈ U) {v₀ : P.bar.X.Raw} (hv : (L⁻¹).RegAt x v₀) :
    ∃ r a d b, Expansion P v₀ D.A D.H D.B r a d b x :=
  expansion_at hv (P.bar.π.smoothAt _) (compact_rdim P dim _) (D.leading hx)
    (D.first hx) (fun i => D.second i hx)

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.Written.leftColumn
#print axioms JSP1045.Prym.Graph.LocalColumn.expand
