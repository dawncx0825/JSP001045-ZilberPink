import JSP1045.BoxAt
import JSP1045.MarkAffineChart
import JSP1045.AutomaticFibre

/-! Marked systems with prescribed generators and a retained copy of the
coordinates of an arbitrary parameter tuple. -/
noncomputable section
namespace JSP1045.BettiFrame.Family
open AlgebraicGeometry CategoryTheory Matrix Module Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open Cell Geo MumfordTate SFT PanelGauge
open OAI.AlgebraicGeometry.ZilberPink
open OAI.AlgebraicGeometry.ZilberPink.Period
open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration

variable [Geo.Mixed] [FrameMixed] [Resolution] [Geo.Extraction]
    {H : Hall} {n : Type} [Fintype n] [DecidableEq n] {V : Panel 2 H n}
    {P : SNC H.A} {y : Option (Fin 1) → (base (Sp H.A) ⟶ P.U)}
    {m : Marking H n (P.U.markCell y) 1}

theorem marked_coordinates (hm : m.DefinesRail V.toHodgeSystem)
    (hv : V.Sound) (hp : Moderate V.P) (hi : Complex.I ∈ H.E) (s : H.Mark) :
    ∃ (K : Hall) (u : Pass K H) (r : H.A) (J : Hall) (f : Pass J K),
      u.Inlet r ∧ u.lift K.zero = s ∧
      f.ψ.Etale ∧ f.ψ.Finite ∧ f.lift J.zero = K.zero ∧ Function.Surjective f.lift ∧
      ∀ (i : FI) (ρ : i → J.A), Algebra.adjoin J.E (range ρ) = ⊤ →
      ∃ (X : AffineSystem i) (e : X.H = J),
        HEq X.coord ρ ∧ X.Good ∧ X.HasTate ∧
        ∀ (t : X.H.Mark) {G : AGp (Sp ℂ)} (d : G.SemiData) (x : G.ratPt) (v : LieG G),
        Presents d P y (u.lift (f.lift (e ▸ t))) x → G.exp q v = x →
        ∃ A : Matrix (Option (Index G)) X.n ℂ,
          Function.Surjective A.mulVecLin ∧
          (X.V.fiber t).IsHom ((data d).homology.markedMHS v) A := by
  obtain ⟨K,u,r,C,D,J,f,i,b,hu,hs,et,fin,eq,surj,hb,-,-,comp⟩ :=
    marked_affine_chart hm hv hp hi s
  refine ⟨K,u,r,J,f,hu,hs,et,fin,eq,surj,?_⟩
  intro i' ρ hρ
  have hd : Moderate V.dual.P := PanelGrowth.dual (X := V) hp
  have hm' : Moderate (panel (V.dual.pull u) C D).P := PanelGauge.moderate _ C D (hd.pull u)
  have grow : Moderate b.X.V.P := hm'.pull f
  obtain ⟨b',he,hb'⟩ := wrapAt b.X.V hb.sound grow hb.four b.X.weight b.X.grade hb.W hb.F ρ hρ
  refine ⟨b'.X.plusTate,rfl,heq_of_eq he,hb'.plusTate (f.le (u.le hi)),b'.X.plusTate_hasTate,?_⟩
  intro t G d x v h e
  exact comp t d x v h e
end JSP1045.BettiFrame.Family
