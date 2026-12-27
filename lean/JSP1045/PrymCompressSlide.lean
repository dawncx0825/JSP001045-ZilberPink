import JSP1045.PrymCompress

/-! This refines the argument of PrymCollapseSlide. Retain the
ability to hit a prescribed section after arbitrary changes of base. -/
noncomputable section
set_option maxHeartbeats 340000
namespace JSP1045.Prym.FreeBase
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink AG Jacobi Transport
open MvPolynomial Function

private lemma compressed_anchor_inj {K J : Hall} {e : Pass J K} (pe : e.Principal) (pt : e.Pointed)
    (inj : Injective K.a.toRingHom) : Injective J.a.toRingHom := by
  obtain ⟨r,p⟩ := pe
  let := e.ψ.toAlgebra
  have := p.away
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj r y
  have e : K.a b = 0 := by
    have j := DFunLike.congr_fun pt.anchored b
    rw [← j]
    change J.a.toRingHom (algebraMap K.A J.A b) = 0
    rw [← hb,map_mul,hy,zero_mul]
  have h : b = 0 := inj (e.trans (map_zero _).symm)
  rw [h,map_zero] at hb
  exact (mul_eq_zero.mp hb).resolve_right (p.unit.pow n).ne_zero

variable {H J : Hall} {α : Type} [Finite α]
    (B : FreeBase (hallChart J) α)

theorem compressed_pull {T : Hall} {A : FreeBase (hallChart H) α} (h : A.Compressible)
    (g : Pass T H) (j : Hom T A.Y.H) (hj : A.x.comp j = g.toHom) (hz : j.ψ A.t = 0)
    (inj : Injective T.a.toRingHom) :
    ∃ (J : Hall) (w : Pass J T) (C : FreeBase (hallChart J) α) (d : Hom C.Y.H A.Y.H),
      w.Principal ∧ w.Pointed ∧ A.Radial C (g.comp w) d ∧ C.Centered ∧
      ∀ {L : Hall} (p : Hom L C.Y.H), p.ψ C.t = 0 →
        d.comp p = (j.comp w.toHom).comp (C.x.comp p) := by
  obtain ⟨J,w,pw,lw,F,hf⟩ := free_poly_at T α
  have fi := compressed_anchor_inj pw lw inj
  obtain ⟨C,d,a,k,close⟩ := h g j hj hz w F ⟨hf.prime,hf.collapsible fi⟩
  exact ⟨J,w,C,d,pw,lw,a,k,close⟩

include B in
lemma avoid_compressed (b : B.Centered) (bc : B.Compressible) (u : Pass J H) (c : α → H.A) (p : MvPolynomial (Option α) H.A)
    (hp : IsUnit (u.ψ (eval (splice c 0) p))) (n : ℕ) :
    ∃ C : FreeBase (hallChart J) α, C.Centered ∧ C.Compressible ∧ IsUnit (C.punctured u (X none ^ n * p)) := by
  let D := B.tilt (u.ψ ∘ c)
  obtain ⟨C,l,hl,cx,ct,ck⟩ := D.restrict (D.special u p) (B.face u c p hp)
  have e : C.special u p = l.ψ (D.special u p) := by
    unfold special
    rw [map_eval₂Hom,cx,ct,ck]
    refine eval₂Hom_congr rfl ?_ rfl
    funext i
    cases i <;> rfl
  have db : D.PrimeTime := b.1
  refine ⟨C,⟨db.inlet hl ct,(b.2.tilt _).inlet hl cx ct ck⟩,Compressible.inlet (B := D) (Compressible.tilt bc (u.ψ ∘ c)) hl cx ct ck,?_⟩
  rw [map_mul,map_pow]
  have xt : C.punctured u (X none) = C.star.loc.ψ C.t := by
    rw [punctured,RingHom.comp_apply,special,eval₂Hom_X']
    rfl
  rw [xt]
  have ok : IsUnit (C.special u p) := e.symm ▸ hl.unit
  exact (C.star.inlet.unit.pow n).mul (ok.map C.star.loc.ψ)

variable (H) in
theorem radial_compressed (inj : Injective H.a.toRingHom)
    (d : MvPolynomial (Option α) H.A) (hd : d ≠ 0) :
    ∃ (J : Hall) (u : Pass J H) (C : FreeBase (hallChart J) α),
      u.Principal ∧ u.Pointed ∧ C.Centered ∧ C.Compressible ∧ IsUnit (C.punctured u d) := by
  let := GeometricPeriods.Tin.of_prerequisites
  have : Infinite H.A := Infinite.of_injective _ (algebraMap ℚ H.A).injective
  obtain ⟨p,n,c,rfl,ne⟩ := split_time d hd
  obtain ⟨K,v,hv,pv⟩ := Pass.inlet _ ((map_ne_zero_iff H.a.toRingHom inj).mpr ne)
  obtain ⟨J,w,pw,lw,F,hf⟩ := free_poly_at K α
  have fi := compressed_anchor_inj (hv.principal.comp pw) (pv.comp lw) inj
  obtain ⟨C,ft,cp,a⟩ := F.avoid_compressed ⟨hf.prime,hf.collapsible fi⟩ hf.compressible (v.comp w) c p (hv.unit.map w.ψ) n
  exact ⟨J,v.comp w,C,hv.principal.comp pw,pv.comp lw,ft,cp,a⟩

variable (B : FreeBase (hallChart H) α)

theorem slide_compressed (inj : Injective H.a.toRingHom)
    (r : B.star.U.A) (hr : r ≠ 0) :
    ∃ (J : Hall) (u : Pass J H) (C : FreeBase (hallChart J) α)
      (p : Pass C.star.U.H B.star.U.H), u.Principal ∧ u.Pointed ∧
        B.Slide C u p ∧ C.Centered ∧ C.Compressible ∧ IsUnit (p.ψ r) := by
  obtain ⟨d,hd,inv⟩ := B.chart_inverse r hr
  obtain ⟨J,u,C,op,pt,ft,cp,hu⟩ := radial_compressed H inj d hd
  obtain ⟨j,hj,unit⟩ := inv C.star.U.A (C.punctured u) hu
  have b (a : H.A) : j (B.star.loc.ψ (B.x.ψ a)) = C.star.loc.ψ (C.x.ψ (u.ψ a)) := by
    have h := hj (MvPolynomial.C a)
    rw [coord,aevalTower_C,punctured,RingHom.comp_apply,special,eval₂Hom_C] at h
    exact h
  have tk (i : Option α) :
      j (B.star.loc.ψ (splice B.k B.t i)) = C.star.loc.ψ (splice C.k C.t i) := by
    have h := hj (X i)
    rw [coord,aevalTower_X,punctured,RingHom.comp_apply,special,eval₂Hom_X'] at h
    exact h
  let g : Hom C.star.U.H B.star.U.H :=
    ⟨j,u.le,fun e => by
      have h := b (algebraMap H.E H.A e)
      change j ((B.x.comp B.star.loc).ψ (algebraMap H.E H.A e)) =
        (u.toHom.comp (C.x.comp C.star.loc)).ψ (algebraMap H.E H.A e) at h
      rw [Hom.comm,Hom.comm] at h
      exact h⟩
  obtain ⟨p,e⟩ := g.exists_pass
  change p.toHom = g at e
  refine ⟨J,u,C,p,op,pt,?_,ft,cp,?_⟩
  · constructor
    · rw [e]
      exact Hom.ext (RingHom.ext b)
    · rw [e]
      exact tk none
    · intro i
      rw [e]
      exact tk (some i)
  · rw [e]
    exact unit

end JSP1045.Prym.FreeBase
#print axioms JSP1045.Prym.FreeBase.slide_compressed
#print axioms JSP1045.Prym.FreeBase.compressed_pull
