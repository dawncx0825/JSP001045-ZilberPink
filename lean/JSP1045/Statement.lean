import JSP1045.HeckeUnion

/-! A direct statement of the two clauses in MathDB 316098.
A mixed Shimura variety is represented as an open and closed union
of components of an algebraic variety in a Pink system. The special
locus uses the whole Hecke correspondence on the image of a subdatum.
The ambient dimension is held fixed throughout. -/
noncomputable section
namespace JSP1045.Statement
open AlgebraicGeometry Set OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink AG

def Conclusion (X : Type) [Var X] (special : Set X → Prop) : Prop :=
  ∀ V : Set X, ZI V → ZC V →
    {W | Maximal (fun W : Set X =>
      ∃ T : Set X, special T ∧ AG.Comp (V ∩ T) W ∧
        dimZ W + dimZ (Set.univ : Set X) > dimZ V + dimZ T) W}.Finite

def Semi : Prop :=
  ∀ (G : AGp (Sp ℂ)) (d : G.SemiData),
    Conclusion (Points d) (fun T =>
      ∃ H : AddSubgroup (Points d), ZC (H : Set (Points d)) ∧
        @IsConnected _ (zar (Points d)) (H : Set (Points d)) ∧
        ∃ t : Points d, (∃ n : ℕ, 0 < n ∧ n • t = 0) ∧
          T = (fun x => x + t) '' (H : Set (Points d)))

def Mixed : Prop :=
  ∀ (X : Type) [Var X] (special : Set X → Prop),
    (∃ (s : Pink.System) (D : Pink.Datum) (K : D.Level) (i : X → s.S D K),
      Imm i ∧ ZC (range i) ∧ ZO (range i) ∧
      ∀ T, special T ↔ ∃ (E : Pink.Datum) (f : E.Hom D), f.Emb ∧
        ∃ r : D.P.af, AG.Comp
          {z | ∃ a x, (∃ b y, (s.S D K).proj (f.φ.af b * 1) (f.map y) =
            (s.S D K).proj a x) ∧ (s.S D K).proj (a * r) x = z} (i '' T)) →
    Conclusion X special

def Problem : Prop := Semi ∧ Mixed

theorem specification : Problem ↔ SemiabelianTarget ∧ CorrespondenceTarget := Iff.rfl

end JSP1045.Statement
#print axioms JSP1045.Statement.specification
