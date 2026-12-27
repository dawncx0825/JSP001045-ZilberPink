import JSP1045.PinkPolarBox
import JSP1045.PinkPolarCompact

/-! Vertical compactness from a bound on imaginary central coordinates. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge
open Filter Set Topology
attribute [local instance 100] LieRing.ofAssociativeRing

namespace PolarOrigin

theorem vertical_representatives {m n : PointedDomain} (O : PolarOrigin m)
    (p : Middle m) {q : m.Hom n} (hq : q.φ.RQ) (K : m.Level)
    {S : Set n.dom} (hs : IsCompact S) (B : Set m.dom)
    (b : ∀ x ∈ B, q.onDom x ∈ S)
    (inv : ∀ g ∈ m.Gamma K, ∀ x ∈ B, q.onDom (m.act g x) = q.onDom x → m.act g x ∈ B)
    (bd : ∀ W : Set p.V, IsCompact W → ∃ R : ℝ, ∀ x ∈ B, O.middle p x ∈ W →
      ∀ i j, |(O.center x i j).im| ≤ R) :
    ∃ L : Set m.dom, IsCompact L ∧ ∀ x ∈ B, ∃ g ∈ m.Gamma K,
      q.onDom (m.act g x) = q.onDom x ∧ m.act g x ∈ L := by
  obtain ⟨W,kw,move⟩ := O.middle_box p hq K
  obtain ⟨R,r⟩ := bd W kw
  obtain ⟨C,kc,shift⟩ := O.central_box p hq K R
  obtain ⟨L,kl,a⟩ := O.coordinates_compact p hq hs kw kc
  refine ⟨L,kl,fun x hx => ?_⟩
  obtain ⟨g,hg,eg,h⟩ := move x
  obtain ⟨u,hu,eu,em,d⟩ := shift _ (r _ (inv g hg x hx eg) h)
  refine ⟨u*g,mul_mem hu hg,?_⟩
  rw [act_mul (m.Gamma_moves K hu) (m.Gamma_moves K hg)]
  exact ⟨eu.trans eg,a _ ((eu.trans eg).symm ▸ b x hx) (em.symm ▸ h) d⟩

end PolarOrigin
#print axioms PolarOrigin.vertical_representatives
end JSP1045.PinkBridge
