import JSP1045.DenseInduction
import JSP1045.HallDominance
import JSP1045.HallAssembly

/-! Passage from families of Hodge systems on dense charts to the
semiabelian statement. No chart needs to contain a specified point. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Set Matrix Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open Cell Geo MumfordTate SFT
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.Period
open OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
open OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration
open BettiFrame.Family
variable {G : AGp (Sp ℂ)} {d : G.SemiData} {Y Z : Set (Points d)}
  {H J K : Hall} {P : SNC H.A} {y : Option (Fin 1) → (SFT.base (Sp H.A) ⟶ P.U)}
  {n : FI}

def Projects (P : SNC H.A) (y : Option (Fin 1) → (SFT.base (Sp H.A) ⟶ P.U))
    (f : Pass J H) (V : Panel 2 J n) : Prop :=
  ∀ (s : J.Mark) {G' : AGp (Sp ℂ)} (d' : G'.SemiData)
    (z : G'.ratPt) (v : LieG G'),
    Presents d' P y (f.lift s) z → expG d' v = z →
    ∃ A : Matrix (Option (BettiFrame.Index G')) n ℂ,
      Function.Surjective A.mulVecLin ∧
      (V.fiber s).IsHom ((BettiFrame.data d').homology.markedMHS v) A

lemma Projects.pull {f : Pass J H} {V : Panel 2 J n} (pr : Projects P y f V)
    (g : Pass K J) : Projects P y (f.comp g) (V.pull g) :=
  fun s _ d z v h e => pr (g.lift s) d z v h e

def Qualified (V : Panel 2 J n) : Prop :=
  ∀ (i : FI) (ρ : i → J.A), Algebra.adjoin J.E (range ρ) = ⊤ →
    ∃ b : Box i V, b.coord = ρ ∧ b.X.Good ∧ b.X.HasTate ∧ Native Finished b.X

def Equipped (P : SNC H.A) (y : Option (Fin 1) → (SFT.base (Sp H.A) ⟶ P.U)) : Prop :=
  ∃ (J : Hall) (f : Pass J H) (n : FI) (V : Panel 2 J n),
    DenseFinite f ∧ Projects P y f V ∧ Qualified V

theorem Model.on_open (p : Model d Y Z P y) (q : Equipped P y) :
    ∃ U, ZO U ∧ (Z ∩ U).Nonempty ∧ ∃ w : Presentation d Y (Z ∩ U), w.Verified := by
  obtain ⟨J,f,n,V,h,pr,qual⟩ := q
  obtain ⟨i,ρ,ι,κ,l,gen,hb,hc,hl⟩ := p.generators f
  obtain ⟨b,e,g,t,fin⟩ := qual (one i) ρ gen
  subst ρ
  exact p.assemble (X := b.X) f h.finite h.dominant ι κ l hb hc hl g t fin pr

def Stratum (d : G.SemiData) (Y Z : Set (Points d)) : Prop :=
  ∃ (H : Hall) (P : SNC H.A) (y : Option (Fin 1) → (SFT.base (Sp H.A) ⟶ P.U)),
    Nonempty (Model d Y Z P y) ∧ Equipped P y

theorem semi_of_strata
    (strata : ∀ (G : AGp (Sp ℂ)) (d : G.SemiData) (Y : Set (Points d)),
      ZI Y → ZC Y → ∀ Z ⊆ Y, ZI Z → ZC Z → Stratum d Y Z) :
    SemiabelianTarget := by
  intro G d Y iy cy
  let A := fun W => Maximal (Atypical (torsionCoset d) Y) W
  have a (W) (h : A W) := maximal_coset_optimal d cy h
  suffices {W | A W ∧ W ⊆ Y}.Finite from this.subset fun W h => ⟨h,(a W h).subset⟩
  refine finite_on_strata A (fun W h => (a W h).irr) (Y := Y) ?_ Y Subset.rfl iy cy
  intro Z s iz cz
  obtain ⟨H,P,y,⟨p⟩,q⟩ := strata G d Y iy cy Z s iz cz
  obtain ⟨U,op,ne,w,v⟩ := p.on_open q
  exact ⟨U,op,ne,w.on_stratum cy v op Subset.rfl⟩

end JSP1045.HallTile
