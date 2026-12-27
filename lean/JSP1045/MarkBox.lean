import JSP1045.MarkSystem
import JSP1045.MarkAffineChart
import JSP1045.ArcUpper
import JSP1045.DetGrowth

/-! From a marked SNC family on a smooth affine to an affine system
containing a Tate summand, through two principal restrictions and a
finite étale cover. The final quotient is stated over the original family. -/
noncomputable section
namespace JSP1045.BettiFrame.Family

open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open Cell Geo MumfordTate SFT PanelGauge
open OAI.AlgebraicGeometry.ZilberPink.Period
open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration

variable {H : Hall}

theorem moderate_of_arcs [Geo.Comparison] {X : Cell (SchFT H.A)}
    {n : Type} [Fintype n] [DecidableEq n] {m : Marking H n X 1}
    {d : Basis n H.A (X.HN 1)} {V : Panel 2 H n} (h : m.DefinesPeriodFrame d V)
    {A : Type} [SACoord A] [TopologicalSpace A] [SASpace Set.univ A]
    (supply : PanelGrowth.ArcSupply H A (X := X) d)
    {a : H.A} {c : ℂ} (he : ∀ s, (V.P s).val.det ^ 2 = c * H.eval s a)
    (fit : ∃ ω, V.Fits ω) : Moderate V.P := by
  have hU : PanelGrowth.Upper V.P := supply.upper (q := m) (A := A) (P := V.P) h.period fit.choose_spec.cont
  intro S _ _ _ x cx sx b hb
  exact PanelGrowth.Upper.det_line (H := H) (P := V.P) (a := a) (c := c) hU he x cx sx b hb

variable [Geo.Mixed] [LogFam.EvalFacts] [BettiMarkingLaws] [FrameMixed]
    [Resolution] [Geo.Extraction]

theorem marked_box (P : SNC H.A) (y : Option (Fin 1) → (base (Sp H.A) ⟶ P.U))
    (hi : Complex.I ∈ H.E) (s : H.Mark) :
    ∃ (L : Hall) (g : Pass L H) (w : H.A) (Q : SNC L.A)
      (z : Option (Fin 1) → (base (Sp L.A) ⟶ Q.U)) (a : Cart (Sp.map g.ψ) Q.U P.U)
      (n : ℕ) (m : Marking L (Fin n) (Q.U.markCell z) 1)
      (dR : Basis (Fin n) L.A ((Q.U.markCell z).HN 1)) (V : Panel 2 L (Fin n)),
      g.Inlet w ∧ g.Principal ∧ g.lift L.zero = s ∧ (∀ i, (Cart.base _).Comm a (z i) (y i)) ∧
      m.Lattice ∧ m.DefinesPeriodFrame dR V ∧ V.Integral ∧ V.BettiIntegral ∧
      (V.Sound ↔ ∃ ω, V.Fits ω) ∧ ((∃ ω, V.Fits ω) → Moderate V.P →
    ∃ (K : Hall) (u : Pass K L) (r : L.A) (C : GL (Fin n) ℚ) (D : GL (Fin n) K.A)
      (J : Hall) (f : Pass J K) (i : FI)
      (b : Box (n := FI.of (Fin n)) i ((panel (V.dual.pull u) C D).pull f)),
      u.Inlet r ∧ u.Principal ∧ u.lift K.zero = L.zero ∧
      f.ψ.Etale ∧ f.ψ.Finite ∧ f.lift J.zero = K.zero ∧ Function.Surjective f.lift ∧
      b.X.Good ∧ b.X.plusTate.Good ∧ b.X.plusTate.HasTate ∧
      ∀ (t : J.Mark) {G : AGp (Sp ℂ)} (d : G.SemiData) (x : G.ratPt) (v : LieG G),
      Presents d P y (g.lift (u.lift (f.lift t))) x → G.exp q v = x →
      ∃ A : Matrix (Option (Index G)) b.X.plusTate.n ℂ,
        Function.Surjective A.mulVecLin ∧
        (b.X.plusTate.V.fiber t).IsHom ((data d).homology.markedMHS v) A) := by
  obtain ⟨L,g,w,Q,z,a,n,m,dR,V,hg,hs,ha,hm,hV,hI,hB,-,snd⟩ := marked_system P y s
  refine ⟨L,g,w,Q,z,a,n,m,dR,V,hg,hg.principal,hs,ha,hm,hV,hI,hB,snd,?_⟩
  intro fit growth
  obtain ⟨K,u,r,C,D,J,f,i,b,hu,he,et,fin,hf,surj,hb,good,tate,comp⟩ :=
    marked_affine_chart (V := V) (P := Q) (y := z) hV.toDefinesRail
      (snd.mpr fit) growth (g.le hi) L.zero
  refine ⟨K,u,r,C,D,J,f,i,b,hu,hu.principal,he,et,fin,hf,surj,hb,good,tate,?_⟩
  intro t G d x v h e
  exact comp t d x v (h.pull (Q := Q) a ha) e

end JSP1045.BettiFrame.Family
#print axioms JSP1045.BettiFrame.Family.moderate_of_arcs
#print axioms JSP1045.BettiFrame.Family.marked_box

