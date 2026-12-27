import JSP1045.PrymFlexible

/-! Avoid any nonzero denominator while retaining a chart morphism
at time zero. The new chart still admits the same operation. -/
noncomputable section
set_option maxHeartbeats 230000
namespace JSP1045.Prym.FreeBase
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport
open Function

private lemma remove_power {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (t : A) (nt : ¬ IsUnit t) (b : A) (hb : b ≠ 0) :
    ∃ n : ℕ, ∃ c : A, b = t^n*c ∧ ¬ t ∣ c := by
  let R : Set (Ideal A) := {I | ∃ n : ℕ, ∃ c : A, b = t^n*c ∧ I = Ideal.span {c}}
  have ne : R.Nonempty := ⟨_,0,b,by simp,rfl⟩
  obtain ⟨_,⟨n,c,hc,rfl⟩,top⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstanceAs (IsNoetherian A A)) R ne
  refine ⟨n,c,hc,?_⟩
  rintro ⟨d,eq⟩
  have e : b = t^(n+1)*d := by rw [hc,eq,pow_succ,mul_assoc]
  have nd := right_ne_zero_of_mul (show t^(n+1)*d ≠ 0 from e ▸ hb)
  apply top _ (show Ideal.span {d} ∈ R from ⟨_,_,e,rfl⟩)
  rw [lt_iff_le_not_ge,Ideal.span_singleton_le_span_singleton,
    Ideal.span_singleton_le_span_singleton]
  refine ⟨⟨t,eq.trans (mul_comm ..)⟩,?_⟩
  rintro ⟨w,hw⟩
  apply nt
  exact isUnit_iff_exists_inv.mpr ⟨w, (mul_left_cancel₀ nd (by
    rw [← mul_assoc,mul_comm d t,← eq,← hw,mul_one]))⟩

variable {H : Hall} {α : Type} [Finite α] {B : FreeBase (hallChart H) α}

theorem Flexible.avoid (h : B.Flexible) (inj : Injective H.a.toRingHom)
    (r : B.star.U.A) (hr : r ≠ 0) :
    ∃ (J : Hall) (u : Pass J H) (C : FreeBase (hallChart J) α) (d : Hom C.Y.H B.Y.H)
      (a : Pass C.star.U.H B.star.U.H),
      u.Principal ∧ u.Pointed ∧ B.Radial C u d ∧ C.Flexible ∧ B.Slide C u a ∧
        B.star.loc.comp a.toHom = d.comp C.star.loc ∧ IsUnit (a.ψ r) := by
  have : IsNoetherianRing B.Y.A := Algebra.FiniteType.isNoetherianRing H.E _
  let := B.star.loc.ψ.toAlgebra
  have := B.star.inlet.away
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj B.t r
  change r * B.star.loc.ψ B.t ^ n = B.star.loc.ψ b at hb
  have nz : b ≠ 0 := by
    intro e
    rw [e,map_zero] at hb
    exact mul_ne_zero hr (pow_ne_zero _ B.star.inlet.unit.ne_zero) hb
  obtain ⟨σ,hσ⟩ := PrimeTime.point (h.centered inj).1
  have ht := (hσ _).mpr (dvd_refl B.t)
  have nt : ¬ IsUnit B.t := fun w => (w.map σ).ne_zero ht
  obtain ⟨m,c,e,good⟩ := remove_power B.t nt b nz
  obtain ⟨J,u,C,d,pr,pt,a,hc,un⟩ := h.lift_unit inj c σ.toRingHom ht (mt (hσ c).mp good)
  obtain ⟨v,slide,comm⟩ := a.onStar
  refine ⟨J,u,C,d,v,pr,pt,a,hc,slide,comm,?_⟩
  have eq : v.ψ (B.star.loc.ψ b) = C.star.loc.ψ (d.ψ b) := RingHom.congr_fun (congrArg Hom.ψ comm) b
  rw [← hb,map_mul] at eq
  apply isUnit_of_mul_isUnit_left (y := v.ψ (B.star.loc.ψ B.t ^ n))
  exact eq.symm ▸ (show IsUnit (C.star.loc.ψ (d.ψ b)) from by
    rw [e,map_mul,map_pow,a.time,map_mul,map_pow]
    exact (C.star.inlet.unit.pow m).mul (un.map _))

end JSP1045.Prym.FreeBase
#print axioms JSP1045.Prym.FreeBase.Flexible.avoid
