import JSP1045.SemiFinal

open AlgebraicGeometry Set OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open JSP1045

#check JSP1045.semiabelian_finiteness
#print JSP1045.SemiabelianTarget
#print JSP1045.Atypical
#print JSP1045.torsionCoset
#print axioms JSP1045.semiabelian_finiteness
#print axioms Availability.Direct.live

theorem explicit_semiabelian_statement
    (G : AGp (Sp ℂ)) (d : G.SemiData) (V : Set (Points d)) (hi : ZI V) (hc : ZC V) :
    {W | Maximal (fun W : Set (Points d) =>
      ∃ T : Set (Points d),
        (∃ H : AddSubgroup (Points d), ZC (H : Set (Points d)) ∧
          @IsConnected _ (zar (Points d)) (H : Set (Points d)) ∧
          ∃ t : Points d, (∃ n : ℕ, 0 < n ∧ n • t = 0) ∧
            T = (fun x => x + t) '' (H : Set (Points d))) ∧
        AG.Comp (V ∩ T) W ∧
        dimZ W + dimZ (Set.univ : Set (Points d)) > dimZ V + dimZ T) W}.Finite :=
  JSP1045.semiabelian_finiteness G d V hi hc

#print axioms explicit_semiabelian_statement
