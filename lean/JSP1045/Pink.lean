import JSP1045.Atypical
import OAI.AlgebraicGeometry.ZilberPink.DegreeBound
import OAI.AlgebraicGeometry.ZilberPink.AG.Projective
import OAI.AlgebraicGeometry.ZilberPink.AG.Iso
import OAI.AlgebraicGeometry.ZilberPink.Transfer.Optimality
import OAI.NumberTheory.Transcendence.Geo.Proj.RelMat

/-! Reduction to the exact statement of the upstream computable degree bound. -/
noncomputable section
namespace JSP1045
open CategoryTheory _root_.AlgebraicGeometry Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG

variable {S : Type} [Var S] {sp : Set S → Prop} {cm Y Z : Set S}

theorem mixedImmersion (h : Pink.IsMixed S sp cm) :
    ∃ n : ℕ, ∃ j : S → CP (Fin n), Imm j := by
  obtain ⟨s,D,K,i,hi,-,-,-,-⟩ := h
  obtain ⟨I,hI,j,hj⟩ := AG.quasiProjective_iff.mp (hi.quasiProjective (s.S D K).qp)
  let : Finite I := hI
  let := Fintype.ofFinite I
  let e : model (CP I) ≅ model (CP (Fin (Fintype.card I))) :=
    PSpace.relPerm (Sp ℂ) (Fintype.equivFin I)
  have hperm := IsoMorph.onPts (X := CP I) (Y := CP (Fin (Fintype.card I))) e.hom
  exact ⟨_,_,hperm.imm.comp hj⟩

theorem mixedOptimalFinite (boundThm : DegreeBound) (h : Pink.IsMixed S sp cm) (hi : ZI Y) (hc : ZC Y) :
    SpecialSpec sp ∧ {Z | Optimal sp Y Z}.Finite := by
  obtain ⟨n,j,hj⟩ := mixedImmersion h
  obtain ⟨hs,hb⟩ := boundThm S sp cm h
  obtain ⟨F, -, bound⟩ := hb j hj
  obtain ⟨L, hL, -⟩ := bound _ Y hi hc.zlc (le_refl _)
  exact ⟨hs, L.finite_toSet.subset (fun Z hZ => (hL Z).mpr hZ)⟩

theorem mixedMaximalFinite (boundThm : DegreeBound) (h : Pink.IsMixed S sp cm) (hi : ZI Y) (hc : ZC Y) :
    {Z | Maximal (Atypical sp Y) Z}.Finite := by
  obtain ⟨hs,hf⟩ := mixedOptimalFinite boundThm h hi hc
  exact hf.subset (fun Z hZ => maximalOptimal hs hc hZ)

end JSP1045
