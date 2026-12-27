import JSP1045.DiffMarked
import JSP1045.MarkedRoute
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FilteredComparison

/-! A single extra principal restriction supplies étale coordinates.
The connection is then automatic on the marked open pair. -/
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

def RemainingTests (P : SNC H.A) (y : Option (Fin 1) → (SFT.base (Sp H.A) ⟶ P.U)) : Prop :=
  ∀ (L : Hall) (g : Pass L H) (Q : SNC L.A)
    (z : Option (Fin 1) → (SFT.base (Sp L.A) ⟶ Q.U)) (a : Cart (Sp.map g.ψ) Q.U P.U)
    (n : ℕ) (m : Marking L (Fin n) (Q.U.markCell z) 1)
    (dR : Basis (Fin n) L.A ((Q.U.markCell z).HN 1)) (V : Panel 2 L (Fin n)),
    g.Principal → (∀ i, (Cart.base _).Comm a (z i) (y i)) →
    m.Lattice → m.DefinesPeriodFrame dR V → V.Integral → V.BettiIntegral →
    (V.Sound → PanelGrowth.Upper V.P) ∧
    (V.Sound → ∀ (K : Hall) (u : Pass K L) (C : GL (Fin n) ℚ) (D : GL (Fin n) K.A)
      (J : Hall) (f : Pass J K) (i : FI)
      (b : Box (n := FI.of (Fin n)) i ((panel (V.dual.pull u) C D).pull f)),
      u.Principal → f.ψ.Etale → f.ψ.Finite → Function.Surjective f.lift →
      b.X.Good → Measured b.X.V)

variable [Geo.Mixed] [LogFam.EvalFacts] [BettiMarkingLaws] [FrameMixed]
    [Resolution] [Geo.Extraction] [Betti.AnRegular]

set_option maxHeartbeats 900000 in
theorem RemainingTests.equip (h : RemainingTests P y) (hi : Complex.I ∈ H.E)
    (ar : Services) : Equipped P y := by
  let : GeometricPeriods.Tin := GeometricPeriods.Tin.of_prerequisites
  obtain ⟨J,p,_,pp,ι,fi,t,etch⟩ := oriel_etched H.zero
  obtain ⟨A,v,c,hc,_⟩ := base_sections p P y
  obtain ⟨L,g,w,Q,z,a,n,m,dR,V,_,pg,_,comm,lat,frame,int,bet,sound,box⟩ :=
    marked_box A v (p.le hi) J.zero
  have eq : Sp.map g.ψ ≫ Sp.map p.ψ = Sp.map (p.comp g).ψ := (Sp.map_comp ..).symm
  obtain ⟨up,measure⟩ := h L (p.comp g) Q z ((a.comp c).cast eq) n m dR V
    (pp.comp pg) (fun j => comm_chain eq (comm j) (hc j)) lat frame int bet
  have fit := marked_fits (pass_etched etch pg) frame
  have hv := sound.mpr fit
  obtain ⟨K,u,r,C,D,J,f,i,b,_,pu,_,et,fin,_,surj,hb,_,_,pr⟩ :=
    box fit (PanelGrowth.Upper.moderate hv bet (up hv))
  have mes := measure hv K u C D J f i b pu et fin surj hb
  have df : DenseFinite (g.comp (u.comp f)) :=
    (DenseFinite.principal pg).comp ((DenseFinite.principal pu).comp (DenseFinite.cover fin surj))
  refine mes.equip ar hi ((DenseFinite.principal pp).comp df) ?_
  intro r G d x l pres e
  exact pr r d x l (Presents.pull (u := p) (t := g.lift (u.lift (f.lift r))) pres c hc) e

end JSP1045.HallTile
#print axioms JSP1045.HallTile.RemainingTests.equip
