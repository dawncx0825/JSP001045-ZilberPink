import JSP1045.PrymIntegral
import JSP1045.SliceActual

/-! A finite set of algebraic coefficients of a geometric section
can be put in the ring of a single generically finite Hall. -/
noncomputable section
namespace JSP1045.HallTile
open Function Set OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
variable {K : Hall}

lemma pointed_comm {J : Hall} {u : Pass J K} (e : u.Pointed) (z : K.A) :
    J.a (u.ψ z) = K.a z := DFunLike.congr_fun e.anchored z

set_option maxHeartbeats 780000 in
theorem adjoin_coefficients (inj : Injective K.a.toRingHom) (F : Set ℂ) (hf : F.Finite)
    (alg : letI := K.a.toRingHom.toAlgebra; ∀ z ∈ F, IsAlgebraic K.A z) :
    ∃ (J : Hall) (e : Pass J K), DenseFinite e ∧ e.lift J.zero = K.zero ∧
      Injective J.a.toRingHom ∧ F ⊆ range J.a.toRingHom := by
  classical
  let := GeometricPeriods.Tin.of_prerequisites
  let := hf.fintype
  let := K.a.toRingHom.toAlgebra
  choose r nr ir using fun z : F => (alg z.val z.prop).exists_integral_multiple
  let t : F → ℂ := fun z => r z • z.val
  let A := Algebra.adjoin K.A (range t)
  have : Module.Finite K.A A := Algebra.finite_adjoin_of_finite_of_isIntegral (finite_range t)
    (by rintro _ ⟨z,rfl⟩; exact ir z)
  obtain ⟨J,u,du,pu,ji,w⟩ := finite_chart inj A.val.toRingHom rfl
  let a := ∏ z : F, u.ψ (r z)
  have ha : J.a a ≠ 0 := by
    unfold a
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun z _ => ?_
    rw [pointed_comm pu]
    exact (map_ne_zero_iff K.a.toRingHom inj).mpr (nr z)
  obtain ⟨L,v,hv,pv⟩ := Pass.inlet a ha
  have op : v.Principal := ⟨a,hv⟩
  have li := principal_generic op (show v.lift L.zero = J.zero from pv)
    (by rwa [J.loc_zero])
  refine ⟨L,u.comp v,du.comp (DenseFinite.principal op),pu.comp pv,li,?_⟩
  intro x hx
  let z : F := ⟨x,hx⟩
  obtain ⟨b,hb⟩ := w (show t z ∈ range A.val.toRingHom from
    ⟨⟨t z,Algebra.subset_adjoin ⟨z,rfl⟩⟩,rfl⟩)
  have unit : IsUnit (v.ψ (u.ψ (r z))) := isUnit_of_dvd_unit
    (map_dvd v.ψ (Finset.dvd_prod_of_mem (fun i => u.ψ (r i)) (Finset.mem_univ z))) hv.unit
  obtain ⟨c,hc⟩ := (show v.ψ (u.ψ (r z)) ∣ v.ψ b from unit.dvd)
  refine ⟨c,?_⟩
  apply mul_left_cancel₀ ((map_ne_zero_iff K.a.toRingHom inj).mpr (nr z))
  change K.a (r z) * L.a c = K.a (r z) * x
  have et : K.a (r z) * x = t z := (Algebra.smul_def (r z) z.val).symm
  rw [et,← pointed_comm pu,← pointed_comm pv,← map_mul,← hc,pointed_comm pv]
  exact hb

end JSP1045.HallTile
#print axioms JSP1045.HallTile.adjoin_coefficients
