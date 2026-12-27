import JSP1045.PrymFitted

/-! A radial change that sends all the new time-zero sections with the
same base to the same old section. This is stable under a principal
restriction, including restrictions that meet the central divisor. -/
noncomputable section
set_option maxHeartbeats 270000
namespace JSP1045.Prym.FreeBase
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport
open MvPolynomial Function
variable {H J : Hall} {α : Type} [Finite α]
    {B B' : FreeBase (hallChart H) α} {C : FreeBase (hallChart J) α}

def Collapses {B : FreeBase (hallChart H) α} (C : FreeBase (hallChart J) α) (d : Hom C.Y.H B.Y.H) : Prop :=
  ∀ {T : Hall} (p q : Hom T C.Y.H), p.ψ C.t = 0 → q.ψ C.t = 0 →
    C.x.comp p = C.x.comp q → d.comp p = d.comp q

def Collapsible (B : FreeBase (hallChart H) α) : Prop :=
  ∀ (a : B.Y.A) (σ : B.Y.A →+* ℂ), σ B.t = 0 → σ a ≠ 0 →
    ∃ (J : Hall) (u : Pass J H) (C : FreeBase (hallChart J) α) (d : Hom C.Y.H B.Y.H),
      u.Principal ∧ u.Pointed ∧ B.Radial C u d ∧ IsUnit (d.ψ a) ∧ Collapses (B := B) C d

theorem Collapsible.adjustable (h : B.Collapsible) : B.Adjustable := by
  intro a σ ht ha
  obtain ⟨J,u,C,d,op,pt,g,unit,-⟩ := h a σ ht ha
  exact ⟨J,u,C,d,op,pt,g,unit⟩

theorem Collapsible.tilt (h : B.Collapsible) (c : α → H.A) :
    (B.tilt c).Collapsible := by
  intro a σ ht ha
  obtain ⟨J,u,C,d,op,pt,g,unit,close⟩ := h a σ ht ha
  refine ⟨J,u,C.tilt (u.ψ ∘ c),d,op,pt,⟨g.base,g.time,fun i => ?_⟩,unit,close⟩
  change d.ψ (B.x.ψ (c i) + B.t * B.k i) = C.x.ψ (u.ψ (c i)) + C.t * C.k i
  rw [map_add,map_mul,g.time,g.free]
  exact congrArg (· + C.t * C.k i) (RingHom.congr_fun (congrArg Hom.ψ g.base.symm) _)

theorem Collapses.section_at {d : Hom C.Y.H B.Y.H} {u : Pass J H}
    (c : Collapses (B := B) C d) (v : B.Radial C u d) :
    ∃ j : Hom J B.Y.H, j.ψ B.t = 0 ∧ B.x.comp j = u.toHom ∧
      ∀ {T : Hall} (p : Hom T C.Y.H), p.ψ C.t = 0 → d.comp p = j.comp (C.x.comp p) := by
  obtain ⟨i,x,t,-⟩ := C.reach 1 one_ne_zero
  refine ⟨d.comp i,by rw [Hom.comp_ψ,RingHom.comp_apply,v.time,t],?_,?_⟩
  · rw [← Hom.comp_assoc,← v.base,Hom.comp_assoc,x];rfl
  intro T p z
  rw [Hom.comp_assoc]
  apply c p _ z
  · rw [Hom.comp_ψ,RingHom.comp_apply,t,map_zero]
  rw [← Hom.comp_assoc,x];rfl

lemma Collapsible.inlet (h : B.Collapsible) {l : Hom B'.Y.H B.Y.H} {r : B.Y.A}
    (hl : l.Inlet r) (x : B'.x = B.x.comp l) (t : B'.t = l.ψ B.t)
    (k : B'.k = l.ψ ∘ B.k) : B'.Collapsible := by
  intro a σ ht ha
  let := l.ψ.toAlgebra
  have := hl.away
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj r a
  change a * l.ψ r ^ n = l.ψ b at hb
  have un : σ (l.ψ r) ≠ 0 := (hl.unit.map σ).ne_zero
  have nz : (σ.comp l.ψ) (b*r) ≠ 0 := by
    rw [RingHom.comp_apply,map_mul,← hb,map_mul,map_mul,map_pow]
    exact mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ un)) un
  obtain ⟨J,u,C,d,op,pt,g,w,close⟩ := h _ _ (by rw [RingHom.comp_apply,← t];exact ht) nz
  rw [map_mul] at w
  obtain ⟨d',rfl⟩ := hl.factor d (isUnit_of_mul_isUnit_right w)
  refine ⟨J,u,C,d',op,pt,⟨by rw [x,Hom.comp_assoc,g.base],by rw [t];exact g.time,
    fun i => by rw [k];exact g.free i⟩,?_,?_⟩
  · have wb : IsUnit (d'.ψ (l.ψ b)) := isUnit_of_mul_isUnit_left w
    rw [← hb,map_mul] at wb
    exact isUnit_of_mul_isUnit_left wb
  intro T p q zp zq e
  apply Hom.ext
  apply IsLocalization.ringHom_ext (Submonoid.powers r)
  exact congrArg Hom.ψ (close p q zp zq e)

end JSP1045.Prym.FreeBase
#print axioms JSP1045.Prym.FreeBase.Collapsible.inlet
