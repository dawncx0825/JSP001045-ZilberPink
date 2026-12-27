import JSP1045.FibreMorph

/-! For a scheme map from an irreducible complex variety to a hall
the embedding of constants is fixed by one point. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence
open PeriodBounds.MarkedSystems SFT
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG

variable {X : Type} [Var X] {J : Hall}

def evaluate (p : (model X).X ⟶ Sp J.A) (x : X) : J.A →+* ℂ :=
  (p.pt (points X x).val).toRingHom

lemma regular_evaluate (p : (model X).X ⟶ Sp J.A) (t : J.A) :
    Morph (fun x => evaluate p x t) :=
  (morph_valΓ (X := X) (Sp.adj p t)).congr fun _ => Scheme.pt.evalΓ_adj _ _ _

lemma constant_embedding (p : (model X).X ⟶ Sp J.A) (irr : ZI (univ : Set X))
    (x₀ : X) (e : p.pt (points X x₀).val = J.a.pt) (x : X) :
    ∃ s : J.Pt, s.pt = p.pt (points X x).val := by
  let F (σ : J.E →ₐ[ℚ] ℂ) := ⋂ t : J.E, {z : X | evaluate p z (algebraMap J.E J.A t) = σ t}
  have cl (σ) : ZC (F σ) := zc_iInter fun t =>
    zc_eq (regular_evaluate p _) (Morph.const _)
  have all : univ ⊆ ⋃ σ, F σ := by
    intro z _
    let σ := ((evaluate p z).comp (algebraMap J.E J.A)).toRatAlgHom
    exact mem_iUnion.mpr ⟨σ,mem_iInter.mpr fun _ => rfl⟩
  obtain ⟨σ,h⟩ := irr.subset_iUnion cl all
  have eq (z : X) (t : J.E) : evaluate p z (algebraMap J.E J.A t) = σ t :=
    mem_iInter.mp (h (mem_univ z)) t
  have fixed (t : J.E) : evaluate p x (algebraMap J.E J.A t) = algebraMap J.E ℂ t := by
    rw [eq,← eq x₀,evaluate,e,Sol.toRingHom_pt]
    exact J.a.commutes _
  exact ⟨⟨evaluate p x,fixed⟩,Sp.pt_toRingHom _⟩

end JSP1045.HallTile
