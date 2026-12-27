import JSP1045.PrymDominant
import JSP1045.MarkHallPoint

/-! Adjoin integral coefficients by taking a smooth immersed chart of
a finite cover through the prescribed generic complex point. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

variable {K : Hall}

set_option maxHeartbeats 600000 in
lemma finite_chart (inj : Injective K.a.toRingHom)
    {A : Type} [CommRing A] [Algebra K.A A] [Module.Finite K.A A]
    (x : A →+* ℂ) (e : x.comp (algebraMap K.A A) = K.a.toRingHom) :
    ∃ (J : Hall) (u : Pass J K), DenseFinite u ∧ u.Pointed ∧
      Injective J.a.toRingHom ∧ range x ⊆ range J.a.toRingHom := by
  let π := Sp.map (algebraMap K.A A)
  have : LocallyOfFiniteType π := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  obtain ⟨J,g,i,hi,ji,hg,w,pt⟩ := BettiFrame.Family.hall_point π (Sp.pt x)
    (by simp [π,e])
  obtain ⟨u,gu,p⟩ := Hom.Anchored.exists_pointed (f := g) hg
  subst g
  have ui : Injective u.ψ := by
    have a : J.a.toRingHom.comp u.ψ = K.a.toRingHom := congrArg Sol.toRingHom hg
    exact Injective.of_comp (f := J.a.toRingHom) (g := u.ψ) (by rw [← a] at inj; exact inj)
  refine ⟨J,u,⟨?_,dense_of_injective u.toHom ui⟩,p,ji,?_⟩
  · intro T h
    apply (h.biUnion fun s _ => show (u.toHom.pt ⁻¹' {s}).Finite from ?_).subset
      (fun z hz => mem_biUnion hz (show z ∈ u.toHom.pt ⁻¹' {u.toHom.pt z} from rfl))
    let t : K.A →+* ℂ := s.toRingHom
    let := t.toAlgebra
    let v (z : J.Pt) := i.pt (Sp.pt z.toRingHom)
    have c (z : J.Pt) : (v z).toRingHom.comp (algebraMap K.A A) = (u.toHom.pt z).toRingHom := by
      have b : π.pt (v z) = (Sp.map u.ψ).pt (Sp.pt z.toRingHom) :=
        congrArg (fun f => Scheme.Hom.pt f (Sp.pt z.toRingHom)) w
      have h := congrArg Scheme.pt.toRingHom b
      simp only [π,Sp.map_pt,Sp.toRingHom_pt] at h
      exact h
    let embed : ↥(u.toHom.pt ⁻¹' {s}) → (A →ₐ[K.A] ℂ) := fun z =>
      { (v z.val).toRingHom with commutes' := fun r => DFunLike.congr_fun ((c z.val).trans (congrArg Sol.toRingHom (show u.toHom.pt z.val = s from z.prop))) r }
    apply finite_coe_iff.mp
    apply Finite.of_injective embed
    intro z z' eq
    have h : v z.val = v z'.val := by
      have k : (v z.val).toRingHom = (v z'.val).toRingHom := congrArg AlgHom.toRingHom eq
      simpa using congrArg Sp.pt k
    have a := i.pt_injective h
    have r : z.val.toRingHom = z'.val.toRingHom := by simpa using congrArg Scheme.pt.toRingHom a
    exact Subtype.ext (Sol.ext fun b => DFunLike.congr_fun r b)
  · rintro _ ⟨r,rfl⟩
    refine ⟨Sp.pre i r,?_⟩
    have q := congrArg Scheme.pt.toRingHom pt
    rw [← Sp.map_pre i,Sp.map_pt,Sp.toRingHom_pt,Sp.toRingHom_pt,Sp.toRingHom_pt] at q
    exact DFunLike.congr_fun q r

end JSP1045.HallTile
#print axioms JSP1045.HallTile.finite_chart
