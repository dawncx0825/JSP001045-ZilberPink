import JSP1045.PrymDivClock
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-! On the whole pencil the bad times are exactly the critical
values, and each bad fiber has a unique critical point. -/
noncomputable section
set_option maxHeartbeats 98000
namespace JSP1045.Prym.BranchSystem
open AlgebraicGeometry CategoryTheory Scheme Set Filter Topology
open OAI.NumberTheory.Transcendence Analytic
open DoubleCover

section

variable {X : SchFT ℂ} {L : X.X.Line} {s h : X.X.Raw} {W : BranchSystem L s h X.π}
    {u v : W.ι → ℂ} (p : W.Pencil u v)
include p

lemma Pencil.lift_zero (x : X.ratPt) {t : ℂ}
    (hz : x.val.eval (W.sectionAt (u + t • v)) = 0) :
    ∃ y : (W.away v).ratPt, (W.inc v).pt y = x ∧ t = W.time u v y := by
  have hv : x ∈ range (W.inc v).pt := by
    rw [SFT.mem_range_openImm _ x,(W.reg v).mem_unitOpen]
    by_contra hn
    have he := (pt.eval_eq_zero_iff x.val _).mpr hn
    rw [W.sectionAt_line,map_add,map_mul,he,mul_zero,add_zero] at hz
    exact (pt.eval_eq_zero_iff _ _).mp hz (p.disjoint _ hn)
  obtain ⟨y,rfl⟩ := hv
  exact ⟨y,rfl,(W.eval_line_zero_iff _ _ _ _).mp hz⟩

lemma Pencil.bad_iff [Smooth X.π] (t : ℂ) :
    u + t • v ∉ W.good ↔ t ∈ W.exceptional u v := by
  constructor
  · intro h
    let a := W.sectionAt (u + t • v)
    have ht : (simpleAt X.π a)ᶜ.Nonempty := by
      exact not_forall.mp h |>.imp fun _ => id
    obtain ⟨x,hx⟩ := SFT.exists_ratPt_mem (X := X) ht
      (simpleAt_open (W.reg _)).isClosed_compl.isLocallyClosed
    have hn : ¬ IsUnit (a x.val.support) := by
      intro hu
      exact hx (fun h => False.elim (h hu))
    obtain ⟨y,rfl,hy⟩ := p.lift_zero (t := t) x ((pt.eval_eq_zero_iff _ _).mpr hn)
    refine ⟨y,?_,hy.symm⟩
    by_contra nc
    exact hx (fun _ => W.coord_time hy nc)
  · rintro ⟨x,hx,rfl⟩
    exact W.bad_time hx

lemma Pencil.unique_critical [Smooth X.π] {t : ℂ} (ht : u + t • v ∉ W.good) :
    ∃! x, x ∈ W.critical u v ∧ W.time u v x = t := by
  obtain ⟨x,hx,rfl⟩ := (p.bad_iff t).mp ht
  exact ⟨x,⟨hx,rfl⟩,fun y hy => p.distinct hy.1 hx hy.2⟩

end

variable {R : Type} [CommRing R] {X : SchFT R} {Y : SchFT ℂ}
    {L : X.X.Line} {s h : X.X.Raw} (W : BranchSystem L s h X.π)
    {σ : R →+* ℂ} (b : SFT.Cart (Sp.map σ) Y X)

include b in
lemma integral_fiber [Connectivity] [Smooth X.π] [ConnectedSpace (X.π.An (Sp.pt σ))] :
    IsIntegral Y.X := by
  have e : (Sp.map σ).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt σ := by simp
  have : ConnectedSpace Y.ratPt :=
    (b.pb.anHomeomorph e).symm.surjective.connectedSpace (b.pb.anHomeomorph e).symm.continuous
  have := (Connectivity.conn_iff Y (Sp.pt (RingHom.id ℂ))).mp this
  have : Smooth Y.π := MorphismProperty.of_isPullback b.pb inferInstance
  exact Y.π.isIntegral_of_smooth

lemma general_linked_at [Connectivity] [Smooth X.π] [IsProper X.π]
    [ConnectedSpace (X.π.An (Sp.pt σ))] (hd : ∀ x, X.π.rdim x = 1) :
    ∀ᶠ v in generalCoefficients W.ι ℂ, ∀ᶠ u in generalCoefficients W.ι ℂ,
      (W.pull b.pb).Linked u v := by
  have := integral_fiber b
  have : Smooth Y.π := MorphismProperty.of_isPullback b.pb inferInstance
  have : IsProper Y.π := MorphismProperty.of_isPullback b.pb inferInstance
  exact (W.pull b.pb).general_linked (fun y => (Hom.rdim_baseChange b.pb y).trans (hd _))

theorem linked_fiber [Connectivity] [Smooth X.π] [IsProper X.π] (hd : ∀ x, X.π.rdim x = 1)
    (q : (Sp R).pt ℂ) [ConnectedSpace (X.π.An q)] :
    ∀ᶠ v in generalCoefficients W.ι ℂ, ∀ᶠ u in generalCoefficients W.ι ℂ,
      (W.fiber q).Linked u v ∧ v ≠ 0 ∧
      {x : X.π.An q | coef W.w X.π q v x = 0}.Finite ∧
      (∀ x, coef W.w X.π q v x = 0 → coef W.w X.π q u x ≠ 0) ∧
      ∀ x : X.π.An q, 0 < cdim x := by
  have hr := W.general_fiber hd q
  have hj : ∀ᶠ v in generalCoefficients W.ι ℂ, ∀ᶠ u in generalCoefficients W.ι ℂ,
      (W.fiber q).Linked u v := by
    obtain ⟨σ,rfl⟩ : ∃ σ, Sp.pt σ = q := ⟨_,Sp.pt_toRingHom q⟩
    let P := fun τ : R →+* ℂ => ∀ᶠ v in generalCoefficients W.ι ℂ,
      ∀ᶠ u in generalCoefficients W.ι ℂ, (W.pull (X.cart (Sp.map τ)).pb).Linked u v
    exact (congrArg P (Sp.toRingHom_pt σ)).mpr (W.general_linked_at _ hd)
  exact (hj.and hr).mono fun _ h => (h.1.and h.2).mono fun _ k => ⟨k.1,k.2.2⟩

end JSP1045.Prym.BranchSystem
#print axioms JSP1045.Prym.BranchSystem.linked_fiber
#print axioms JSP1045.Prym.BranchSystem.Pencil.unique_critical
