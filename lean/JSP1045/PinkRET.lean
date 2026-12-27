import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Routes.RiemannExistence
import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothAn
import OAI.AlgebraicGeometry.ZilberPink.AG.Spaces
import OAI.NumberTheory.Transcendence.Geo.RET.Components
import OAI.NumberTheory.Transcendence.Geo.Along.An
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

noncomputable section
namespace JSP1045.PinkBridge
open Set Topology CategoryTheory _root_.AlgebraicGeometry
open OAI.AlgebraicGeometry.ZilberPink AG
open OAI.NumberTheory.Transcendence Analytic

/-- Algebraize a connected finite analytic covering over a countable field of
definition, then transport the covering and its point identification to ℂ. -/
theorem algebraize_cover {X E : Type} [Var X] [TopologicalSpace E] [T2Space E]
    [ConnectedSpace E] (f : E → X) (sm : Smooth (model X).π)
    (qp : IsQuasiProjective (model X).π) (hp : IsProperMap f) (hl : IsLocalHomeomorph f)
    (k : Type) [Field k] [Countable k] [IsAlgClosed k] (i : k →+* ℂ)
    (V : SchFT k) (sv : Smooth V.π) (e : V.baseChange (Sp.map i) ≅ model X) :
    ∃ (Y : Type) (_ : Var Y) (p : Y → X) (h : E ≃ₜ Y),
      Smooth (model Y).π ∧ IsQuasiProjective (model Y).π ∧ Morph p ∧
      (∀ y, (p ⁻¹' {y}).Finite) ∧ (∀ y, HolIsoAt p y) ∧ p ∘ h = f := by
  have := Jacobi.ret
  let u := Sp.map i
  let s := Sp.pt (RingHom.id ℂ)
  let b : SFT.Cart u (model X) V :=
    ((SFT.Cart.ofIso e.symm).comp (V.cart u)).cast (Category.id_comp _)
  let B : X ≃ₜ V.pt (u.pt s) := (pointsHomeo X).trans (b.ptHomeo rfl)
  obtain ⟨W,q,j,finite,etale,eq⟩ :=
    FiniteRET.algebraize_connected_source (X := V) (s := u.pt s) (B ∘ f)
      (B.isProperMap.comp hp) (B.isLocalHomeomorph.comp hl)
  let A := W.baseChange u
  let a := W.cart u
  let r : A ⟶ model X := a.liftMap b q
  have sq : a.Comm b r q := a.comm_liftMap b q
  have fr : IsFinite r.hom := MorphismProperty.of_isPullback (P := @IsFinite) sq.pb finite
  have er : Etale r.hom := MorphismProperty.of_isPullback (P := @Etale) sq.pb etale
  have sa : Smooth A.π := by rw [← r.over]; infer_instance
  have := Smooth.isReduced A.π
  let Y := AG.Space A
  let p : Y → X := onPts (X := Y) (Y := X) r
  let D : Y ≃ₜ W.pt (u.pt s) := (pointsHomeo Y).trans (a.ptHomeo rfl)
  let h := j.trans D.symm
  have mp : Morph p := morph_onPts _
  refine ⟨Y,inferInstance,p,h,sa,?_,mp,?_,?_,?_⟩
  · obtain ⟨L,hl⟩ := IsQuasiProjective.exists_isAmple (model X).π
    exact (hl.pull_affine r.hom).isQuasiProjective _
  · intro y
    refine ((r.hom.finite_preimage_singleton (supp y)).preimage
      (supp_injective (X := Y)).injOn).subset ?_
    intro z hz
    change p z = y at hz
    change r.hom (supp z) = supp y
    exact (hom_supp (Y := X) r z).trans (congrArg supp hz)
  · intro y
    apply mp.holIsoAt_of_etaleAt
    change (morph_onPts (X := Y) (Y := X) r).arrow.hom.EtaleAt (supp y)
    rw [Morph.arrow_onPts]
    exact r.hom.etaleAt _
  · have comm (z : Y) : B (p z) = q.pt (D z) := by
      change b.pt (points X (onPts r z)) = q.pt (a.pt (points Y z))
      rw [← pt_points]
      exact sq.pt _
    funext x
    apply B.injective
    change B (p (D.symm (j x))) = B (f x)
    rw [comm,D.apply_symm_apply]
    exact congrFun eq x

#print axioms algebraize_cover
end JSP1045.PinkBridge
