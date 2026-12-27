import OAI.NumberTheory.Transcendence.Geo.An.SNCConnected
import OAI.NumberTheory.Transcendence.Geo.An.Propagation
import OAI.NumberTheory.Transcendence.Geo.Deligne.SnPair
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ArithmeticSystem
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads

/-! Propagate path connectedness in a smooth family with relative
normal crossing compactification, including nonproper fibers. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry Set
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

private lemma connected_of_preimage {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [ConnectedSpace B] (f : A → B) (hd : DenseRange f)
    (local_conn : ∀ y, ∃ V, y ∈ V ∧ IsOpen V ∧ IsConnected (f ⁻¹' V)) :
    ConnectedSpace A := by
  refine connectedSpace_iff_clopen.mpr ⟨hd.nonempty_iff.mpr inferInstance,fun U hu => ?_⟩
  have h (y) (hy : y ∈ closure (f '' U)) :
      ∃ V, y ∈ V ∧ IsOpen V ∧ f ⁻¹' V ⊆ U := by
    obtain ⟨V,hyv,hv,hc⟩ := local_conn y
    obtain ⟨_,hz,x,hx,rfl⟩ := mem_closure_iff.mp hy V hv hyv
    exact ⟨V,hyv,hv,hc.2.subset_isClopen hu ⟨x,hz,hx⟩⟩
  have cl : IsClopen (closure (f '' U)) := by
    refine ⟨isClosed_closure,isOpen_iff_forall_mem_open.mpr fun y hy => ?_⟩
    obtain ⟨V,hyv,hv,hs⟩ := h y hy
    refine ⟨V,?_,hv,hyv⟩
    intro z hz
    exact closure_mono (show V ∩ range f ⊆ f '' U by
      rintro _ ⟨hx,x,rfl⟩
      exact ⟨x,hs hx,rfl⟩) (hv.inter_closure ⟨hz,hd z⟩)
  have he : U = f ⁻¹' closure (f '' U) := by
    refine Set.Subset.antisymm (fun x hx => subset_closure ⟨x,hx,rfl⟩) (fun x hx => ?_)
    obtain ⟨V,hv,_,hs⟩ := h (f x) hx
    exact hs hv
  rw [he]
  rcases preconnectedSpace_iff_clopen.mp (inferInstance : PreconnectedSpace B) _ cl with h|h
  · exact Or.inl (by rw [h,preimage_empty])
  · exact Or.inr (by rw [h,preimage_univ])

lemma snc_open_connected {S : Scheme.{0}} (Q : SnPair S) (s : S.pt ℂ)
    [ConnectedSpace (Q.bar.pt s)] : PathConnectedSpace (Q.U.pt s) := by
  have := Analytic.CManifold.lpc (Q.U.pt s)
  rw [pathConnectedSpace_iff_connectedSpace]
  apply connected_of_preimage (Q.j.an s)
    (SFT.denseRange_an_of_snc Q.snc Q.j (fun x => (Q.range x).mpr) s)
  intro y
  obtain ⟨V,hy,hv,_,hc⟩ := SFT.exists_connected_an_of_snc Q.snc Q.j
    (fun x => (Q.range x).mpr) s y univ Filter.univ_mem
  exact ⟨V,hy,hv,hc⟩

theorem snc_connected {H : Hall} (Q : SNC H.A)
    (h : PathConnectedSpace (Q.U.pt (H.seat (H.loc H.zero)))) (s : H.Pt) :
    PathConnectedSpace (Q.U.pt (H.seat s)) := by
  have := SFT.pathConnectedSpace_pt_of_snc Q.snc Q.j
    (fun x => (Q.range x).mpr) (H.seat (H.loc H.zero))
  let := Analytic.PropagateConnected.assemblyStep
  have : ConnectedSpace (Q.bar.pt (H.seat s)) :=
    (Analytic.PropagateConnected.iff Q.bar.π H.seat H.seat.continuous (H.loc H.zero) s).mp
      inferInstance
  exact snc_open_connected Q _

end JSP1045.HallTile
#print axioms JSP1045.HallTile.snc_connected
