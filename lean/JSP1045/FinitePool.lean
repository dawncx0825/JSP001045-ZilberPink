import OAI.AlgebraicGeometry.ZilberPink.Transfer.Universal
import OAI.AlgebraicGeometry.ZilberPink.Transfer.Tile
import OAI.AlgebraicGeometry.ZilberPink.AG.Components

/-! A bound on integer equations leaves only finitely many possible
components, with no degree calculation on the ambient space. -/
noncomputable section
namespace JSP1045
open Set OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.NumberTheory.Transcendence.Groups

theorem finite_pool (T : Tile) (r : ℕ) (J : FI) (m : ℕ) :
    {Z : Set (T.Ext r J) | T.IntOutput m Z}.Finite := by
  classical
  obtain ⟨L,_,hL⟩ := Tile.exists_cheap_list (T.iext r J) m
  have pool := L.finite_toSet.powerset.biUnion
    (fun P _ => finite_comp (T.space r J ∩ Tile.zeros P))
  apply pool.subset
  rintro Z ⟨_,⟨P,hp,rfl⟩,hz⟩
  exact mem_biUnion (show P ∈ 𝒫 (↑L : Set _) from fun p h => (hL p).mpr (hp p h)) hz

end JSP1045
