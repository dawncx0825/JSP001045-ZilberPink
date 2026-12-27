import JSP1045.PrymCompressSlide

/-! A polynomial parameter chart, allowing a finite number of radial
changes of origin and principal restrictions. Unlike mere existence
of a section this condition survives repeated removal of denominators. -/
noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym.FreeBase
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport
open MvPolynomial Function

variable {H J : Hall} {α : Type} [Finite α]
    {B B' : FreeBase (hallChart H) α}

inductive Flexible {H : Hall} {α : Type} [Finite α] : FreeBase (hallChart H) α → Prop
| poly {B : FreeBase (hallChart H) α} (h : PolynomialBase B) : Flexible B
| tilt {B : FreeBase (hallChart H) α} (h : Flexible B) (c : α → H.A) : Flexible (B.tilt c)
| inlet {B C : FreeBase (hallChart H) α} (h : Flexible B)
    {l : Hom C.Y.H B.Y.H} {r : B.Y.A} (hl : l.Inlet r)
    (x : C.x = B.x.comp l) (t : C.t = l.ψ B.t) (k : C.k = l.ψ ∘ B.k) : Flexible C

theorem Flexible.centered (h : B.Flexible) (inj : Injective H.a.toRingHom) : B.Centered := by
  induction h with
  | poly a => exact ⟨a.prime,a.collapsible inj⟩
  | tilt _ c ih => exact ⟨ih.1,ih.2.tilt c⟩
  | inlet _ hl x t k ih => exact ⟨ih.1.inlet hl t,ih.2.inlet hl x t k⟩

def LiftUnit (B : FreeBase (hallChart H) α) : Prop :=
  ∀ (a : B.Y.A) (σ : B.Y.A →+* ℂ), σ B.t = 0 → σ a ≠ 0 →
    ∃ (J : Hall) (u : Pass J H) (C : FreeBase (hallChart J) α) (d : Hom C.Y.H B.Y.H),
      u.Principal ∧ u.Pointed ∧ B.Radial C u d ∧ C.Flexible ∧ IsUnit (d.ψ a)

theorem PolynomialBase.lift_unit (h : B.PolynomialBase) (inj : Injective H.a.toRingHom) :
    B.LiftUnit := by
  intro a σ ht ha
  have : Infinite H.A := Infinite.of_injective _ (algebraMap ℚ H.A).injective
  obtain ⟨p,hp⟩ := (show Surjective B.coords from h) a
  have nz : p ≠ 0 := fun he => ha (by rw [← hp,he,map_zero,map_zero])
  obtain ⟨q,n,c,hq,ne⟩ := split_time p nz
  have pc : eval (splice c 0) p ≠ 0 := by
    cases n with
    | zero => simpa [hq] using ne
    | succ n =>
      exfalso
      apply ha
      rw [← hp,hq,map_mul,map_pow,show B.coords (X none) = B.t from eval₂Hom_X' ..,
        map_mul,map_pow,ht,zero_pow (by omega),zero_mul]
  let := GeometricPeriods.Tin.of_prerequisites
  obtain ⟨K,v,hv,pv⟩ := Pass.inlet _ ((map_ne_zero_iff H.a.toRingHom inj).mpr pc)
  obtain ⟨J,w,pw,lw,F,hf⟩ := free_poly_at K α
  let u := v.comp w
  let G := F.tilt (u.ψ ∘ c)
  have u0 : IsUnit (u.ψ (eval (splice c 0) p)) := hv.unit.map w.ψ
  obtain ⟨C,l,hl,cx,ct,ck⟩ := G.restrict (G.special u p) (F.face u c p u0)
  obtain ⟨d,g,e⟩ := h.radial G u
  have hG : G.Flexible := (Flexible.poly hf).tilt _
  refine ⟨J,u,C,d.comp l,hv.principal.comp pw,pv.comp lw,⟨?_,?_,?_⟩,hG.inlet hl cx ct ck,?_⟩
  · rw [cx,← Hom.comp_assoc,g.base,Hom.comp_assoc]
  · rw [Hom.comp_ψ,RingHom.comp_apply,g.time,ct]
  · intro i
    rw [Hom.comp_ψ,RingHom.comp_apply,g.free,ck]
    rfl
  · rw [← hp,Hom.comp_ψ,RingHom.comp_apply,e]
    exact hl.unit


theorem LiftUnit.tilt (h : B.LiftUnit) (c : α → H.A) :
    (B.tilt c).LiftUnit := by
  intro a σ ht ha
  obtain ⟨J,u,C,d,op,pt,g,fc,unit⟩ := h a σ ht ha
  refine ⟨J,u,C.tilt (u.ψ ∘ c),d,op,pt,⟨g.base,g.time,fun i => ?_⟩,fc.tilt _,unit⟩
  change d.ψ (B.x.ψ (c i) + B.t * B.k i) = C.x.ψ (u.ψ (c i)) + C.t * C.k i
  rw [map_add,map_mul,g.time,g.free]
  exact congrArg (· + C.t * C.k i) (RingHom.congr_fun (congrArg Hom.ψ g.base.symm) _)

lemma LiftUnit.inlet (h : B.LiftUnit) {l : Hom B'.Y.H B.Y.H} {r : B.Y.A}
    (hl : l.Inlet r) (x : B'.x = B.x.comp l) (t : B'.t = l.ψ B.t)
    (k : B'.k = l.ψ ∘ B.k) : B'.LiftUnit := by
  intro a σ ht ha
  let := l.ψ.toAlgebra
  have := hl.away
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj r a
  change a * l.ψ r ^ n = l.ψ b at hb
  have un : σ (l.ψ r) ≠ 0 := (hl.unit.map σ).ne_zero
  have nz : (σ.comp l.ψ) (b*r) ≠ 0 := by
    rw [RingHom.comp_apply,map_mul,← hb,map_mul,map_mul,map_pow]
    exact mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ un)) un
  obtain ⟨J,u,C,d,op,pt,g,fc,w⟩ := h _ _ (by rw [RingHom.comp_apply,← t];exact ht) nz
  rw [map_mul] at w
  obtain ⟨d',rfl⟩ := hl.factor d (isUnit_of_mul_isUnit_right w)
  refine ⟨J,u,C,d',op,pt,⟨by rw [x,Hom.comp_assoc,g.base],by rw [t];exact g.time,
    fun i => by rw [k];exact g.free i⟩,fc,?_⟩
  · have wb : IsUnit (d'.ψ (l.ψ b)) := isUnit_of_mul_isUnit_left w
    rw [← hb,map_mul] at wb
    exact isUnit_of_mul_isUnit_left wb

theorem Flexible.lift_unit (h : B.Flexible) (inj : Injective H.a.toRingHom) :
    B.LiftUnit := by
  induction h with
  | poly a => exact a.lift_unit inj
  | tilt _ c ih => exact ih.tilt c
  | inlet _ hl x t k ih => exact ih.inlet hl x t k

end JSP1045.Prym.FreeBase
#print axioms JSP1045.Prym.FreeBase.Flexible.lift_unit
