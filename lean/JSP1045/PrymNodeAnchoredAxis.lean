import JSP1045.PrymNodeLocalized

/-! An axis on the localized parameter ring with a fixed central
coefficient field. All time and direction coordinates are read through
the original unlocalized base. -/
noncomputable section
set_option maxHeartbeats 220000
namespace JSP1045.Prym.Graph.Generic
open AlgebraicGeometry Filter Topology Function
open OAI.NumberTheory.Transcendence Analytic
variable {A B T : Type} [CommRing A] [CommRing B] [CommRing T] [IsDomain A]
    (i : A →+* B) (r : T →+* B) {e : ℂ → B →+* ℂ} {q : ℂ → (Sp T).pt ℂ}

theorem anchored_axis (w : B →+* ℂ) (hw : Injective (w.comp i))
    (he : ∀ᶠ t in 𝓝[≠] (0:ℂ), HolAt (fun z => Sp.pt (e z)) t)
    (base : ∀ᶠ t in 𝓝[≠] (0:ℂ), (e t).comp i = w.comp i ∧
      (e t).comp r = (q t).toRingHom) :
    ∃ β : ℂ → (Sp (Rx i)).pt ℂ,
      ∀ᶠ t in 𝓝[≠] (0:ℂ), HolAt β t ∧
        (Sp.map ((incl i).comp r)).pt (β t) = q t ∧
        (Sp.map (coeff i)).pt (β t) = Sp.pt ((evaluate i w hw).comp (coeff i)) ∧
        (∀ l, (β t).toRingHom (incl i (r l)) = (q t).toRingHom l) ∧
        ∀ h : Injective ((e t).comp i), (β t).toRingHom = evaluate i (e t) h := by
  have inj : ∀ᶠ t in 𝓝[≠] (0:ℂ), Injective ((e t).comp i) :=
    base.mono fun _ h => by rw [h.1];exact hw
  obtain ⟨f,ef⟩ := lifted_axis i inj he
  refine ⟨fun z => Sp.pt (f z),?_⟩
  filter_upwards [base,inj,ef] with t hb ht h
  have co : (f t).comp ((incl i).comp r) = (q t).toRingHom := by
    rw [h.2 ht,← hb.2]
    exact RingHom.ext (fun l => evaluate_incl i (e t) ht (r l))
  refine ⟨h.1,?_,?_,?_,?_⟩
  · rw [Sp.map_pt,Sp.toRingHom_pt,co,Sp.pt_toRingHom]
  · rw [Sp.map_pt,Sp.toRingHom_pt,h.2 ht,evaluate_coeff i (e t) ht (inj' := hw) hb.1]
  · intro l
    rw [Sp.toRingHom_pt]
    exact DFunLike.congr_fun co l
  · intro l
    rw [Sp.toRingHom_pt,h.2 l]

theorem directions_analytic (hq : HolAt q 0) (l : T) :
    AnalyticAt ℂ (fun z => (q z).toRingHom l) 0 :=
  ((Sp.regAt_toRingHom_apply (q 0) l).comp hq).analyticAt

end JSP1045.Prym.Graph.Generic
#print axioms JSP1045.Prym.Graph.Generic.anchored_axis
#print axioms JSP1045.Prym.Graph.Generic.directions_analytic
