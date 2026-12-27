import JSP1045.PrymDivResolveLog
import OAI.NumberTheory.Transcendence.Geo.Log.SecBC

/-! Ordinary degree-zero sections in affine coordinates. -/
noncomputable section
set_option maxHeartbeats 155000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Function
open OAI.NumberTheory.Transcendence Geo LogFam LogSch

variable {K : Type} [Field K] {X D : SchFT K}

def functionSection (X : SchFT K) (s : Γ(X.X, ⊤)) :
    ((NΓ K).obj (op X)).E 0 :=
  (toNΓ X).f 0 ((rd (Sp.adj X.π)).base s)

lemma functionSection_onto (X : SchFT K) [IsAffine X.X] :
    Surjective (functionSection X) :=
  (toNΓ_bijective X 0).2.comp (rd (Sp.adj X.π)).base.surjective

lemma functionSection_pull (j : D ⟶ X) (s : Γ(X.X, ⊤)) :
    ((NΓ K).map j.op).f 0 (functionSection X s) = functionSection D (j.hom.appTop s) := by
  unfold functionSection
  rw [map_toNΓ]
  erw [Diff.Allows.pieceMap_base]
  rfl

theorem endpoint_lift [IsAffine X.X] [IsAffine D.X] (j : D ⟶ X)
    [IsClosedImmersion j.hom] :
    Surjective (((NΓ K).map j.op).f 0) := by
  intro a
  obtain ⟨s,rfl⟩ := functionSection_onto D a
  obtain ⟨b,hb⟩ := j.hom.app_surjective ⊤ (isAffineOpen_top _) s
  exact ⟨functionSection X b,(functionSection_pull j b).trans (congrArg (functionSection D) hb)⟩

lemma open_lift {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] (s : Γ(X,⊤)) :
    ∃ u : Γ(Y,j.opensRange), ∀ x (hx : j x ∈ j.opensRange),
      j.mapOs x (Y.germOs _ _ hx u) = X.germOs ⊤ x trivial s := by
  let t := X.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ j.opensRange ≤ ⊤)).op s
  have := j.isIso_app j.opensRange le_rfl
  refine ⟨inv (j.app j.opensRange) t, fun x hx => ?_⟩
  rw [j.mapOs_germOs,IsIso.inv_hom_id_apply]
  exact X.germOs_res _ _ _ _

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.endpoint_lift
#print axioms JSP1045.Prym.Graph.open_lift

