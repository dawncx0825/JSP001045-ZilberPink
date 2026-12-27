import JSP1045.ConjDimension
import OAI.AlgebraicGeometry.ZilberPink.AG.FiberLower
import OAI.AlgebraicGeometry.ZilberPink.AG.GroupsDim

/-! Each conjugate fibre has the same dimension. The orbit of a generic
parameter is Zariski dense, so the fibre bound includes all base directions. -/
noncomputable section
namespace JSP1045
open Set Module
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG

variable {X : Type} [Var X] [QForm X] {W : Set X}
variable {I : Type} [Fintype I] {b : X → I → ℂ} {t : I → ℂ}

lemma GenericPoint.orbit {S : Type} [Var S] [QForm S] {s : S}
    (g : GenericPoint univ s) : zcl (range fun σ => qconj σ s) = univ := by
  refine eq_univ_of_univ_subset (g.2 _ zc_zcl ?_ (subset_zcl (mem_range.mpr ⟨1,qconj_one s⟩)))
  apply Defined.zcl
  rintro σ _ ⟨τ,rfl⟩
  exact ⟨σ * τ,qconj_mul σ τ s⟩

lemma conj_fibre (hb : QMorph b) (wf : ∀ x ∈ W, b x = t) (σ : QGal) :
    qconj σ '' W ⊆ spread W ∩ b ⁻¹' {qconj σ t} := by
  refine subset_inter (conj_subset_spread σ) ?_
  rintro _ ⟨x,hx,rfl⟩
  exact (hb.qconj_apply σ x).symm.trans (congrArg (qconj σ) (wf x hx))

theorem spread_dimension (hb : QMorph b) (gt : GenericPoint univ t)
    (ne : W.Nonempty) (wf : ∀ x ∈ W, b x = t) (σ : QGal) :
    dimZ (qconj σ '' W) + finrank ℂ (I → ℂ) ≤ dimZ (spread W) := by
  let D := range fun τ => qconj τ t
  have dim : dimZ D = finrank ℂ (I → ℂ) := by
    rw [← dimZ_zcl,gt.orbit,dimZ_univ_pi_complex,finrank_pi,Nat.card_eq_fintype_card]
  rw [dimZ_conj,add_comm,← dim]
  refine hb.morph.dimZ_add_le (range_nonempty _) ?_ ?_
  · rintro _ ⟨τ,rfl⟩
    obtain ⟨x,hx⟩ := ne
    have h := conj_fibre hb wf τ (mem_image_of_mem _ hx)
    exact ⟨_,h.1,h.2⟩
  · rintro _ ⟨τ,rfl⟩
    exact (dimZ_conj τ W).ge.trans (dimZ_mono (conj_fibre hb wf τ))

end JSP1045
