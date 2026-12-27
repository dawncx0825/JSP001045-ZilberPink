import JSP1045.DenseArithmetic
import JSP1045.MarkBox
import JSP1045.UpperModerate

/-! Joint reduction for a stratified family. The remaining tests concern
periods and arithmetic realization of relative H¹ with two sections. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Set Matrix Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open Cell Geo MumfordTate SFT PanelGauge
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.Period
open OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration
open BettiFrame.Family

variable {H : Hall} {P : SNC H.A} {y : Option (Fin 1) → (SFT.base (Sp H.A) ⟶ P.U)}

def FamilyTests (P : SNC H.A) (y : Option (Fin 1) → (SFT.base (Sp H.A) ⟶ P.U)) : Prop :=
  ∀ (L : Hall) (g : Pass L H) (Q : SNC L.A)
    (z : Option (Fin 1) → (SFT.base (Sp L.A) ⟶ Q.U)) (a : Cart (Sp.map g.ψ) Q.U P.U)
    (n : ℕ) (m : Marking L (Fin n) (Q.U.markCell z) 1)
    (dR : Basis (Fin n) L.A ((Q.U.markCell z).HN 1)) (V : Panel 2 L (Fin n)),
    g.Principal → (∀ i, (Cart.base _).Comm a (z i) (y i)) →
    m.Lattice → m.DefinesPeriodFrame dR V → V.Integral → V.BettiIntegral →
    (∃ ω, V.Fits ω) ∧ (V.Sound → PanelGrowth.Upper V.P) ∧
    (V.Sound → ∀ (K : Hall) (u : Pass K L) (C : GL (Fin n) ℚ) (D : GL (Fin n) K.A)
      (J : Hall) (f : Pass J K) (i : FI)
      (b : Box (n := FI.of (Fin n)) i ((panel (V.dual.pull u) C D).pull f)),
      u.Principal → f.ψ.Etale → f.ψ.Finite → Function.Surjective f.lift →
      b.X.Good → Measured b.X.V)

variable [Geo.Mixed] [LogFam.EvalFacts] [BettiMarkingLaws] [FrameMixed]
    [Resolution] [Geo.Extraction]

set_option maxHeartbeats 900000 in
theorem FamilyTests.equip (h : FamilyTests P y) (hi : Complex.I ∈ H.E)
    (ar : Services) : Equipped P y := by
  obtain ⟨L,g,w,Q,z,a,n,m,dR,V,_,pg,_,comm,lat,frame,int,bet,sound,box⟩ :=
    marked_box P y hi H.zero
  obtain ⟨fit,up,measure⟩ := h L g Q z a n m dR V pg comm lat frame int bet
  have hv := sound.mpr fit
  obtain ⟨K,u,r,C,D,J,f,i,b,_,pu,_,et,fin,_,surj,hb,_,_,pr⟩ :=
    box fit (PanelGrowth.Upper.moderate hv bet (up hv))
  have mes := measure hv K u C D J f i b pu et fin surj hb
  have df : DenseFinite (g.comp (u.comp f)) :=
    (DenseFinite.principal pg).comp ((DenseFinite.principal pu).comp (DenseFinite.cover fin surj))
  exact mes.equip ar hi df pr

def Models : Prop :=
  ∀ (G : AGp (Sp ℂ)) (d : G.SemiData) (Y : Set (Points d)),
    ZI Y → ZC Y → ∀ Z ⊆ Y, ZI Z → ZC Z →
    ∃ (H : Hall) (P : SNC H.A) (y : Option (Fin 1) → (SFT.base (Sp H.A) ⟶ P.U)),
      Complex.I ∈ H.E ∧ Nonempty (Model d Y Z P y) ∧ FamilyTests P y

theorem semi_from_marked (ar : Services) (models : Models) : SemiabelianTarget := by
  apply semi_of_strata
  intro G d Y iy cy Z s iz cz
  obtain ⟨H,P,y,hi,p,t⟩ := models G d Y iy cy Z s iz cz
  exact ⟨H,P,y,p,t.equip hi ar⟩

end JSP1045.HallTile
