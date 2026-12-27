import JSP1045.PrymNearFill
import JSP1045.PrymNearHolGraph

/-! Check the two-component criterion in an ambient analytic slice
covering the time disk near its center. -/
noncomputable section
set_option maxHeartbeats 360000
namespace JSP1045.Prym.Near
open Set Function Filter Topology Metric
open OAI.NumberTheory.Transcendence Betti Analytic MumfordTate.M Plane

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Plots X] [Plots Y]

private lemma pull_compact {U A : Set X} (sub : A ⊆ U)
    (ha : IsCompact A) (ca : IsConnected A) :
    IsCompact (subVal U ⁻¹' A) ∧ IsConnected (subVal U ⁻¹' A) := by
  have eq : subVal U '' (subVal U ⁻¹' A) = A :=
    Subset.antisymm (image_preimage_subset ..) (fun x hx => ⟨⟨x,sub hx⟩,hx,rfl⟩)
  have emb : IsEmbedding (subVal U) := .subtypeVal
  have cc : IsConnected (subVal U '' (subVal U ⁻¹' A)) := eq.symm ▸ ca
  exact ⟨emb.isCompact_iff.mpr (eq.symm ▸ ha),cc.nonempty.of_image,
    emb.isInducing.isPreconnected_image.mp cc.2⟩

theorem two_of_sheets [Purity] [TracePurity] (p : C(X,ℂ))
    (pr : IsProperMap p) (q : C(Y,ℂ)) (reg : BettiRegular Y) (i : C(X,Y))
    (inj : ∀ z w, i z = i w → p z = p w → z = w)
    (iso : ∀ z, p z = 0 → HolIsoAt i z)
    (eq : ∀ z, p z = 0 → ∀ᶠ w in 𝓝 z, q (i w) = p w)
    (L R : Set Y) (A B : Set X) (ca : IsCompact A) (cb : IsCompact B)
    (la : IsConnected A) (lb : IsConnected B)
    (le : ∀ x, x ∈ A ↔ p x = 0 ∧ i x ∈ L) (re : ∀ x, x ∈ B ↔ p x = 0 ∧ i x ∈ R)
    (central : ∀ x, p x = 0 → x ∈ A ∨ x ∈ B)
    (fin : (A ∩ B).Finite) (ne : (A ∩ B).Nonempty)
    (l0 : ∀ y ∈ L, q y = 0) (r0 : ∀ y ∈ R, q y = 0)
    (off : ∀ x, p x = 0 → x ∉ A ∩ B → SmoothTime q (i x))
    (axes : ∀ x ∈ A ∩ B, BranchChart L R (i x)) : TwoComponents p := by
  intro V hv
  obtain ⟨r,hr,sub,emb,f⟩ := small_embedding q p pr i inj iso eq V hv
  let U : Set ℂ := ball 0 r
  let k := subVal (tube p U)
  let j := i.comp k
  have at0 (x) (hx : p x = 0) : x ∈ tube p U := by
    change p x ∈ ball _ _
    rw [hx]
    exact mem_ball_self hr
  obtain ⟨a₁,a₂⟩ := pull_compact (fun x hx => at0 x ((le x).mp hx).1) ca la
  obtain ⟨b₁,b₂⟩ := pull_compact (fun x hx => at0 x ((re x).mp hx).1) cb lb
  have isoj (z : tube p U) : HolIsoAt j z :=
    (f _ z.prop).1.comp (f := k) (x := z)
      (.subtype_val ((isOpen_ball.preimage p.continuous).mem_nhds z.prop))
  have eqj (z : tube p U) : q (j z) = p z.val := (f _ z.prop).2
  refine ⟨U,ball_mem_nhds 0 hr,sub,⟨convex_ball ..,isOpen_ball⟩,
    Crossing.fill (A := k ⁻¹' A) (B := k ⁻¹' B)
      ⟨reg.of_isOpenEmbedding emb,a₁,b₁,a₂,b₂,?_,?_,?_,?_,?_⟩⟩
  · intro z
    exact ⟨central z.val,fun h => h.elim (fun a => ((le _).mp a).1) (fun b => ((re _).mp b).1)⟩
  · change (k ⁻¹' (A ∩ B)).Finite
    exact fin.preimage (show InjOn k _ from Subtype.val_injective.injOn)
  · obtain ⟨x,hx⟩ := ne
    exact ⟨⟨x,at0 x ((le _).mp hx.1).1⟩,hx⟩
  · intro z hz m
    obtain ⟨v,hv⟩ := off z.val hz m
    exact ⟨v ∘ j,(hv.comp (f := j) (x := z) (isoj z)).congr
      (.of_forall fun w => Prod.ext (funext fun _ => eqj w) rfl)⟩
  · intro z hz
    obtain ⟨u,v,h,e⟩ := axes z.val hz
    refine ⟨u ∘ j,v ∘ j,h.comp (f := j) (x := z) (isoj z),?_⟩
    filter_upwards [(j.continuous.tendsto z).eventually e] with w hw
    exact ⟨(le w.val).trans ((and_iff_right_of_imp
      (fun a => (eqj w).symm.trans (l0 _ a))).trans hw.1),
      (re w.val).trans ((and_iff_right_of_imp
      (fun a => (eqj w).symm.trans (r0 _ a))).trans hw.2)⟩

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.two_of_sheets
