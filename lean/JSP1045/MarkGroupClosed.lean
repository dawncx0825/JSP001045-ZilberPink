import JSP1045.MarkGroupSpread
import JSP1045.TwistGroup

/-! Closed subvarieties of a semiabelian variety spread simultaneously.
Take the closures of the images, retaining all inclusions and
irreducibility. Automorphisms fixing the coefficient point act on the
complex fibre and preserve all the original subvarieties. -/
noncomputable section
namespace JSP1045.BettiFrame.Family

open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence
open PeriodBounds.MarkedSystems SFT
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG

attribute [local instance high] zar

variable {G : AGp (Sp ℂ)} (d : G.SemiData) {ι : Type}

theorem spread_group_closed [Resolution] [Finite ι]
    (T : ι → Set (Points d)) (hT : ∀ j, ZC (T j)) (coeff : Finset ℂ) :
    ∃ (H : Hall) (B : AGp (Sp H.A)) (P : SNC H.A)
      (a : AGp.Cart (Sp.map H.a.toRingHom) G B) (E : ι → Set B.alg.X),
      Complex.I ∈ H.E ∧ Function.Injective H.a.toRingHom ∧
      (∀ t ∈ coeff, t ∈ Set.range H.a.toRingHom) ∧ P.U = B.alg ∧
      (Cart.base _).Comm a.alg G.zeroHom B.zeroHom ∧
      ∀ j, IsClosed (E j) ∧ T j = (fun x : Points d => a.alg.hom (supp x)) ⁻¹' E j ∧
        E j = closure ((fun x : Points d => a.alg.hom (supp x)) '' T j) := by
  let V (j : ι) : TopologicalSpace.Closeds G.alg.X := ⟨sch (T j),(hT j).sch_closed⟩
  let D (j : ι) := Scheme.IdealSheafData.vanishingIdeal (V j)
  obtain ⟨H,B,P,a,F,hi,inj,mem,e,zero,hF⟩ := spread_group d D coeff
  let g : Points d → B.alg.X := fun x => a.alg.hom (supp x)
  refine ⟨H,B,P,a,fun j => closure (g '' T j),hi,inj,mem,e,zero,fun j => ⟨isClosed_closure,?_,rfl⟩⟩
  have eq : g ⁻¹' (F j).support = T j := by
    have hh : a.alg.hom ⁻¹' (F j).support = sch (T j) := by
      change (↑((F j).support.preimage a.alg.hom.continuous) : Set G.alg.X) = _
      rw [← Scheme.IdealSheafData.support_comap,hF]
      exact Scheme.IdealSheafData.coe_support_vanishingIdeal _
    exact (congrArg (fun K => supp ⁻¹' K) hh).trans (hT j).zk.preimage_sch
  have sub : g '' T j ⊆ (F j).support := image_subset_iff.mpr eq.symm.subset
  exact Subset.antisymm (fun x hx => subset_closure (mem_image_of_mem g hx))
    ((preimage_mono (closure_minimal sub (F j).support.isClosed)).trans eq.subset)

variable {H : Hall} {B : AGp (Sp H.A)} (a : AGp.Cart (Sp.map H.a.toRingHom) G B)

theorem spread_transport (σ : QGal) (fixed : ∀ z, σ (H.a z) = H.a z) :
    ∃ e : Transport d d,
      (∀ x, a.alg.hom.pt (points (Points d) (e.e x)).val =
        (a.alg.hom.pt (points (Points d) x).val).map σ.toAlgHom.toRingHom) ∧
      ∀ (Y : Set (Points d)) (V : Set B.alg.X),
        Y = (fun x : Points d => a.alg.hom (supp x)) ⁻¹' V → e.e '' Y = Y := by
  have eq : Sp.map σ.toAlgHom.toRingHom ≫ Sp.map H.a.toRingHom = Sp.map H.a.toRingHom := by
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext fixed)
  obtain ⟨c,hc⟩ := factor_group a a eq
  let e := twistTransport d d σ c
  have h (x : Points d) : a.alg.hom.pt (points (Points d) (e.e x)).val =
      (a.alg.hom.pt (points (Points d) x).val).map σ.toAlgHom.toRingHom := by
    change a.alg.hom.pt (points (Points d) (twistAdd d d σ c x)).val = _
    rw [← hc,Scheme.pt.pt_comp,twistAdd_val,Scheme.pt.pt_map,hc]
  refine ⟨e,h,?_⟩
  intro Y V hv
  have stable (x : Points d) : e.e x ∈ Y ↔ x ∈ Y := by
    rw [hv]
    change a.alg.hom (points (Points d) (e.e x)).val.support ∈ V ↔
      a.alg.hom (points (Points d) x).val.support ∈ V
    rw [← Scheme.pt.support_pt,h,Scheme.pt.support_map,Scheme.pt.support_pt]
  refine Subset.antisymm (image_subset_iff.mpr fun x hx => (stable x).mpr hx) ?_
  intro y hy
  obtain ⟨x,rfl⟩ := e.e.surjective y
  exact ⟨x,(stable x).mp hy,rfl⟩

end JSP1045.BettiFrame.Family
#print axioms JSP1045.BettiFrame.Family.spread_group_closed
#print axioms JSP1045.BettiFrame.Family.spread_transport
