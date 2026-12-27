import JSP1045.MarkOpen

/-! A marked family on a principal neighbourhood, with integral marking,
actual de Rham frame, every geometric period matrix and all algebraic
Hodge projectors. The only remaining soundness test is the connection. -/
noncomputable section
namespace JSP1045.BettiFrame.Family
open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Module Cell Geo Function Groups Matrix SFT
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems MumfordTate

variable [Mixed] [LogFam.EvalFacts] [FrameMixed] [BettiMarkingLaws]
    {H : Hall} {I : Type} [Finite I]

theorem free_system (P : SNC H.A) (y : I → (base (Sp H.A) ⟶ P.U))
    [Module.Free H.A ((P.U.markCell y).HN 1)] :
    ∃ (n : ℕ) (m : Marking H (Fin n) (P.U.markCell y) 1)
      (d : Basis (Fin n) H.A ((P.U.markCell y).HN 1)) (V : Panel 2 H (Fin n)),
      m.Lattice ∧ m.DefinesPeriodFrame d V ∧ V.Integral ∧ V.BettiIntegral ∧
      (∀ i, ∃ f, V.Projector i f) ∧ (V.Sound ↔ ∃ ω, V.Fits ω) := by
  have c := compatible P y
  obtain ⟨n,m,hm⟩ := BettiMarkingLaws.lattice H (BettiMarkingLaws.solid c) 1
  obtain ⟨d⟩ := LogModel.frame c m
  obtain ⟨V,hV,hI,hB⟩ := marked_panel P y m hm d
    (fun s => LogModel.period_bc_all (H := H) c 1 _) 2
  have alg := LogModel.panel_projector c hV
  exact ⟨n,m,d,V,hm,hV,hI,hB,alg,fun h => h.fits,
    fun h => marked_sound (P := P) (u := y) hV.toDefinesRail h (alg 1)⟩

theorem marked_system (P : SNC H.A) (y : I → (base (Sp H.A) ⟶ P.U)) (s : H.Mark) :
    ∃ (J : Hall) (u : Pass J H) (r : H.A) (Q : SNC J.A)
      (z : I → (base (Sp J.A) ⟶ Q.U)) (a : Cart (Sp.map u.ψ) Q.U P.U)
      (n : ℕ) (m : Marking J (Fin n) (Q.U.markCell z) 1)
      (d : Basis (Fin n) J.A ((Q.U.markCell z).HN 1)) (V : Panel 2 J (Fin n)),
      u.Inlet r ∧ u.lift J.zero = s ∧ (∀ i, (Cart.base _).Comm a (z i) (y i)) ∧
      m.Lattice ∧ m.DefinesPeriodFrame d V ∧ V.Integral ∧ V.BettiIntegral ∧
      (∀ i, ∃ f, V.Projector i f) ∧ (V.Sound ↔ ∃ ω, V.Fits ω) := by
  obtain ⟨J,u,r,Q,z,a,hu,hs,ha,fr⟩ := marked_open P y s
  obtain ⟨n,m,d,V,h⟩ := free_system (H := J) Q z
  exact ⟨J,u,r,Q,z,a,n,m,d,V,hu,hs,ha,h⟩

end JSP1045.BettiFrame.Family
#print axioms JSP1045.BettiFrame.Family.marked_system

