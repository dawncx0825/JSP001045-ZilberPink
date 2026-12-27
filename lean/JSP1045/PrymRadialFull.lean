import JSP1045.PrymPolyPool
import JSP1045.PrymDivLevel

/-! A change of all parameters extending across zero. It need not be
étale on the face. It preserves the prescribed section coefficients
and time, and yields the same interior family by pullback. -/
noncomputable section
set_option maxHeartbeats 230000
namespace JSP1045.Prym.FreeBase
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport
open MvPolynomial Function

variable {H J : Hall} {α : Type} [Finite α]
    {B : FreeBase (hallChart H) α} {C : FreeBase (hallChart J) α}
    {u : Pass J H} {d : Hom C.Y.H B.Y.H}

structure Radial (B : FreeBase (hallChart H) α) (C : FreeBase (hallChart J) α)
    (u : Pass J H) (d : Hom C.Y.H B.Y.H) : Prop where
  base : u.toHom.comp C.x = B.x.comp d
  time : d.ψ B.t = C.t
  free : ∀ i, d.ψ (B.k i) = C.k i

def Adjustable (B : FreeBase (hallChart H) α) : Prop :=
  ∀ (a : B.Y.A) (σ : B.Y.A →+* ℂ), σ B.t = 0 → σ a ≠ 0 →
    ∃ (J : Hall) (u : Pass J H) (C : FreeBase (hallChart J) α) (d : Hom C.Y.H B.Y.H),
      u.Principal ∧ u.Pointed ∧ B.Radial C u d ∧ IsUnit (d.ψ a)

lemma Radial.onStar (g : B.Radial C u d) : ∃ a : Pass C.star.U.H B.star.U.H,
    B.Slide C u a ∧ B.star.loc.comp a.toHom = d.comp C.star.loc := by
  have t : IsUnit ((d.comp C.star.loc).ψ B.t) := by
    rw [Hom.comp_ψ,RingHom.comp_apply,g.time]
    exact C.star.inlet.unit
  obtain ⟨f,he⟩ := B.star.factor (d.comp C.star.loc) t
  obtain ⟨a,rfl⟩ := f.exists_pass
  have e (r : B.Y.A) : a.ψ (B.star.loc.ψ r) = C.star.loc.ψ (d.ψ r) :=
    RingHom.congr_fun (congrArg Hom.ψ he) r
  refine ⟨a,⟨?_,(e B.t).trans (congrArg _ g.time),fun i =>
    (e _).trans (congrArg _ (g.free i))⟩,he⟩
  rw [Hom.comp_assoc,he,← Hom.comp_assoc,← g.base,Hom.comp_assoc]

lemma Adjustable.tilt (h : B.Adjustable) (c : α → H.A) :
    (B.tilt c).Adjustable := by
  intro a σ ht ha
  obtain ⟨J,u,C,d,op,pt,g,unit⟩ := h a σ ht ha
  refine ⟨J,u,C.tilt (u.ψ ∘ c),d,op,pt,⟨g.base,g.time,fun i => ?_⟩,unit⟩
  change d.ψ (B.x.ψ (c i) + B.t * B.k i) = C.x.ψ (u.ψ (c i)) + C.t * C.k i
  rw [map_add,map_mul,g.time,g.free]
  exact congrArg (· + C.t * C.k i) (RingHom.congr_fun (congrArg Hom.ψ g.base.symm) _)

def coords (B : FreeBase (hallChart H) α) := eval₂Hom B.x.ψ (splice B.k B.t)

theorem coords_injective (B : FreeBase (hallChart H) α) : Injective B.coords := by
  intro p q h
  apply B.coord_inj
  have e (w : Pol (hallChart H) α) : B.star.loc.ψ (B.coords w) = B.coord w := by
    rw [coords,map_eval₂Hom]
    rfl
  rw [← e,← e,h]

theorem PolynomialBase.radial (h : B.PolynomialBase) (C : FreeBase (hallChart J) α)
    (u : Pass J H) : ∃ d : Hom C.Y.H B.Y.H, B.Radial C u d ∧
      ∀ w, d.ψ (B.coords w) = C.special u w := by
  let e := RingEquiv.ofBijective B.coords ⟨B.coords_injective,h⟩
  let f := (C.special u).comp e.symm.toRingHom
  have ef (w) : f (B.coords w) = C.special u w :=
    congrArg (C.special u) (e.symm_apply_apply w)
  have b (x : H.A) : f (B.x.ψ x) = C.x.ψ (u.ψ x) := by
    have k := ef (MvPolynomial.C x)
    rwa [coords,special,eval₂Hom_C,eval₂Hom_C] at k
  have tk (i) : f (splice B.k B.t i) = splice C.k C.t i := by
    have k := ef (X i)
    rwa [coords,special,eval₂Hom_X',eval₂Hom_X'] at k
  let d : Hom C.Y.H B.Y.H :=
    ⟨f,u.le,fun x => by
      have k := b (algebraMap H.E H.A x)
      change f (B.x.ψ (algebraMap H.E H.A x)) =
        (u.toHom.comp C.x).ψ (algebraMap H.E H.A x) at k
      rw [Hom.comm,Hom.comm] at k
      exact k⟩
  exact ⟨d,⟨Hom.ext (RingHom.ext fun x => (b x).symm),tk none,fun i => tk (some i)⟩,ef⟩

end JSP1045.Prym.FreeBase
#print axioms JSP1045.Prym.FreeBase.PolynomialBase.radial
