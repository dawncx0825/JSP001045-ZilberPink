import JSP1045.ComparisonData

/-! A parameter tuple together with algebraic coefficients. A finite
fibre of the coefficient tuple separates the selected parameter branch. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
open OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

variable {G : AGp (Sp ℂ)} {d : G.SemiData} {Y O : Set (Points d)}

namespace Presentation
variable (p : Presentation d Y O)

def Separated : Prop :=
  ∃ (I : FI) (u : p.T.Ext p.r p.J → I → ℂ) (s : I → ℂ), Morph u ∧
    (u '' (p.D ∩ p.b ⁻¹' {p.t})).Finite ∧ ∀ x ∈ p.D, (x ∈ p.F ↔ u x = s)

theorem separated_off (sep : p.Separated) :
    ZC ((p.D ∩ p.b ⁻¹' {p.t}) \ p.F) := by
  obtain ⟨I,u,s,m,h,e⟩ := sep
  let D := p.D ∩ p.b ⁻¹' {p.t}
  have eq : D \ p.F = D ∩ u ⁻¹' ((u '' D) \ {s}) := by
    ext x
    exact ⟨fun h => ⟨h.1,mem_image_of_mem _ h.1,fun k => h.2 ((e x h.1.1).mpr k)⟩,
      fun h => ⟨h.1,fun k => h.2.2 ((e x h.1.1).mp k)⟩⟩
  change ZC (D \ p.F)
  rw [eq]
  exact (p.cd.inter (zc_singleton.preimage p.qmorph_b.morph)).inter
    ((zc_finite h.sdiff).preimage m)

structure Verified : Prop where
  separated : p.Separated
  reverse : ∀ x ∈ p.F, x ∈ p.D → p.j x ∈ Y
  comparison : Nonempty p.ComparisonData
  arithmetic : Native Finished p.X

theorem verified_at (x : Points d) (op : ZO O) (hx : x ∈ O) (v : p.Verified) :
    PresentedAt d Y x := by
  obtain ⟨c⟩ := v.comparison
  exact ⟨O,op,hx,p,v.arithmetic,fun σ =>
    p.fibre_of (p.separated_off v.separated) v.reverse σ (p.compare c σ)⟩
end Presentation

def LocalSystems : Prop :=
  ∀ (G : AGp (Sp ℂ)) (d : G.SemiData) (Y : Set (Points d)),
    ZI Y → ZC Y → ∀ x ∈ Y, ∃ O, ZO O ∧ x ∈ O ∧ ∃ p : Presentation d Y O, p.Verified

theorem semi_of_local_systems (l : Bridges) (s : LocalSystems) : SemiabelianTarget := by
  apply direct_semiabelian l
  intro G d Y i c x hx
  obtain ⟨_,o,h,p,v⟩ := s G d Y i c x hx
  exact p.verified_at x o h v

end JSP1045
