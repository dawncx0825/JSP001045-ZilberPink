import JSP1045.PrymRadialFull

/-! Any denominator which survives at one point of the face can be
removed by adjusting the parameters. This survives a restriction to
a principal open, even one meeting the central divisor. -/
noncomputable section
set_option maxHeartbeats 200000
namespace JSP1045.Prym.FreeBase
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport
open MvPolynomial Function

variable {H : Hall} {α : Type} [Finite α]
    {B B' : FreeBase (hallChart H) α}

lemma Adjustable.inlet (h : B.Adjustable) {l : Hom B'.Y.H B.Y.H} {r : B.Y.A}
    (hl : l.Inlet r) (x : B'.x = B.x.comp l) (t : B'.t = l.ψ B.t)
    (k : B'.k = l.ψ ∘ B.k) : B'.Adjustable := by
  intro a σ ht ha
  let := l.ψ.toAlgebra
  have := hl.away
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj r a
  change a * l.ψ r ^ n = l.ψ b at hb
  have un : σ (l.ψ r) ≠ 0 := (hl.unit.map σ).ne_zero
  have nz : (σ.comp l.ψ) (b*r) ≠ 0 := by
    rw [RingHom.comp_apply,map_mul,← hb,map_mul,map_mul,map_pow]
    exact mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ un)) un
  obtain ⟨J,u,C,d,op,pt,g,w⟩ := h _ _ (by rw [RingHom.comp_apply,← t];exact ht) nz
  rw [map_mul] at w
  obtain ⟨d',rfl⟩ := hl.factor d (isUnit_of_mul_isUnit_right w)
  refine ⟨J,u,C,d',op,pt,⟨by rw [x,Hom.comp_assoc,g.base],by rw [t];exact g.time,
    fun i => by rw [k];exact g.free i⟩,?_⟩
  have wb : IsUnit (d'.ψ (l.ψ b)) := isUnit_of_mul_isUnit_left w
  rw [← hb,map_mul] at wb
  exact isUnit_of_mul_isUnit_left wb

theorem PolynomialBase.adjustable (h : B.PolynomialBase) (inj : Injective H.a.toRingHom) :
    B.Adjustable := by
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
  obtain ⟨J,w,pw,lw,⟨F⟩⟩ := free_at K α
  let u := v.comp w
  let G := F.tilt (u.ψ ∘ c)
  have u0 : IsUnit (u.ψ (eval (splice c 0) p)) := hv.unit.map w.ψ
  obtain ⟨C,l,hl,cx,ct,ck⟩ := G.restrict (G.special u p) (F.face u c p u0)
  obtain ⟨d,g,e⟩ := h.radial G u
  refine ⟨J,u,C,d.comp l,hv.principal.comp pw,pv.comp lw,⟨?_,?_,?_⟩,?_⟩
  · rw [cx,← Hom.comp_assoc,g.base,Hom.comp_assoc]
  · rw [Hom.comp_ψ,RingHom.comp_apply,g.time,ct]
  · intro i
    rw [Hom.comp_ψ,RingHom.comp_apply,g.free,ck]
    rfl
  · rw [← hp,Hom.comp_ψ,RingHom.comp_apply,e]
    exact hl.unit

end JSP1045.Prym.FreeBase
#print axioms JSP1045.Prym.FreeBase.PolynomialBase.adjustable
#print axioms JSP1045.Prym.FreeBase.Adjustable.inlet
