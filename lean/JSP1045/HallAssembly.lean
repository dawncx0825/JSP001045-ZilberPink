import JSP1045.HallModel

/-! Local finite arithmetic input from a marked system on a cover. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Set Matrix Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open Cell Geo MumfordTate SFT
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.Period
open OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
open BettiFrame.Family
variable {G : AGp (Sp ℂ)} {d : G.SemiData} {Y : Set (Points d)} {Z : Set (Points d)}
  {H J K : Hall} {P : SNC H.A} {y : Option (Fin 1) → (SFT.base (Sp H.A) ⟶ P.U)}

namespace Model
variable (p : Model d Y Z P y) {i : FI} {X : AffineSystem (one i)}

set_option maxHeartbeats 900000 in
theorem assemble (a' : Pass X.H H)
    (finite : ∀ S : Set H.Pt, S.Finite → (a'.toHom.pt ⁻¹' S).Finite)
    (dominant : ∃ r : H.A, r ≠ 0 ∧ {s : H.Pt | s r ≠ 0} ⊆ range a'.toHom.pt)
    (ι : p.I → i) (κ : p.C → i) (l : p.L → i)
    (hb : ∀ k, X.coord (0,ι k) = a'.ψ (p.b k))
    (hc : ∀ k, X.coord (0,κ k) = a'.ψ (p.coeff k))
    (hl : ∀ k, X.coord (0,l k) = a'.ψ (p.eqn k))
    (g : X.Good) (t : X.HasTate) (fin : Native Finished X)
    (compat : ∀ (s : X.H.Mark) {G' : AGp (Sp ℂ)} (d' : G'.SemiData)
      (z : G'.ratPt) (v : LieG G'),
      Presents d' P y (a'.lift s) z → expG d' v = z →
      ∃ A : Matrix (Option (BettiFrame.Index G')) X.n ℂ,
        Function.Surjective A.mulVecLin ∧
        (X.V.fiber s).IsHom ((BettiFrame.data d').homology.markedMHS v) A) :
    ∃ O, ZO O ∧ (Z ∩ O).Nonempty ∧ ∃ w : Presentation d Y (Z ∩ O), w.Verified := by
  obtain ⟨r,nz,dom⟩ := dominant
  obtain ⟨O,op,mem,cov⟩ := p.cov r nz
  let a := a'.toHom.pt
  have cl : ZC (a ⁻¹' p.S) := p.c.preimage (qmorph_hall_hom _).morph
  let : Fact (ZLC p.S) := ⟨p.c.zlc⟩
  let : Fact (ZLC (a ⁻¹' p.S)) := ⟨cl.zlc⟩
  have eg (s : X.H.Pt) (k : p.I) : X.coords s (0,ι k) = a s (p.b k) := congrArg s (hb k)
  have ec (s : X.H.Pt) (k : p.C) : X.coords s (0,κ k) = a s (p.coeff k) := congrArg s (hc k)
  have el (s : X.H.Pt) (k : p.L) : X.coords s (0,l k) = a s (p.eqn k) := congrArg s (hl k)
  have eq (s : X.H.Pt) (h : s ∈ a ⁻¹' p.S) :
      (p.j ∘ a) s ∈ Y ↔ s ∈ vanishing X (range l) := by
    refine (p.eq _ h).trans ⟨?_,?_⟩
    · rintro z _ ⟨k,rfl⟩
      exact (el s k).trans (z k)
    · intro z k
      exact (el s k).symm.trans (z _ (mem_range_self k))
  have co : Z ∩ O ⊆ (p.j ∘ a) '' (a ⁻¹' p.S) := by
    rw [image_comp,image_preimage_eq_inter_range]
    exact cov.trans (image_mono (inter_subset_inter_right _ dom))
  let φ : ↥(a ⁻¹' p.S) → p.S := fun z => ⟨_,z.prop⟩
  have m : Morph φ := imm_val.morph_of_comp ((qmorph_hall_hom _).morph.comp morph_val)
  have chart : FiniteChart (a ⁻¹' p.S) (p.j ∘ a) :=
    ⟨p.chart.morph.comp m,fun b => finite _ (p.chart.fibres b)⟩
  let w : Slice X d Y (Z ∩ O) := ⟨g,t,range l,a ⁻¹' p.S,cl,p.j ∘ a,chart,co,
    eq,p.pull_tag a',p.I,ι,p.t,p.generic,fun s h k => (eg s k).trans (p.fixed _ h k)⟩
  refine ⟨O,op,mem,w.pack,w.verified ?_ fin P y a' (fun s h => p.model _ h) compat⟩
  apply w.separated κ p.a
  · apply p.branches.subset
    rintro _ ⟨s,h,rfl⟩
    exact ⟨a s,fun k => (eg s k).symm.trans (h k),(funext (ec s)).symm⟩
  · intro s
    rw [funext (ec s)]
    exact p.fibre _

end Model
end JSP1045.HallTile
