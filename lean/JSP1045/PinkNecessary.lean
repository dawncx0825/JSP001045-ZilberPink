import JSP1045.PinkAllStalks

/-! The coordinate conditions are also necessary. The reverse implication
in this file is independent of the construction from a seed. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology OAI.AlgebraicGeometry.ZilberPink AG Pink
open OAI.NumberTheory.Transcendence Groups Analytic

variable (s : Pink.System) {D E : Datum}

theorem system_pair (K : D.Level) (L : E.Level) (f : D.Hom E) (r : E.P.af)
    (a : D.P.af) (x : D.X) (d : ℕ) (dx : HasDim x d) :
    dimZ (range fun u : ↥(connectedComponent x) =>
      ((s.S D K).proj a u.val,(s.S E L).proj (f.φ.af a * r) (f.map u.val))) ≤ d := by
  let T : E.Level := ⟨_,L.property.conj r⁻¹⟩
  let B : D.Level := K.cut f.φ T
  obtain ⟨J,nj,hc⟩ := QGrp.exists_small_neat B.nhds
  have h : J.val ≤ K.val := fun _ hk => (hc hk).1
  have hf (k) (hk : k ∈ J.val) : r⁻¹ * f.φ.af k * r ∈ L.val := by
    have t := (hc hk).2
    change r⁻¹ * f.φ.af k * r⁻¹⁻¹ ∈ L.val at t
    rwa [inv_inv] at t
  obtain ⟨p,mp,_,ep⟩ := system_projection s h
  obtain ⟨q,mq,eq⟩ := system_comp s J L f r hf
  let P := s.S D J
  let C := connectedComponent (P.proj a x)
  have hi : ZI (univ : Set C) := by
    rw [← imm_val.zi_image_iff,image_univ,Subtype.range_val]
    exact zi_connectedComponent_of_domain (fun u => (P.normal u).1) _
  let z : C := ⟨P.proj a x,mem_connectedComponent⟩
  have ⟨sm,iso⟩ := lift_local P a x id (charted_neat P nj a x)
  have o := zo_connectedComponent (P.proj a x)
  have sz : SmoothPt z := o.openImm_val.smoothPt_iff.mpr sm
  have dd := iso.hasDim_iff.mpr ((o.openImm_val.holIsoAt z).hasDim_iff.mp (sz.hasDim hi))
  have := D.manifold
  have de := (hasDim_iff.mp dd).symm.trans (hasDim_iff.mp dx)
  have e := imm_val.dimZ_image (univ : Set C)
  rw [image_univ,Subtype.range_val] at e
  have le : dimZ C ≤ d := (e.trans de).le
  refine (dimZ_mono ?_).trans ((dimZ_image_le (mp.morph.prodMk mq) C).trans le)
  rintro _ ⟨u,rfl⟩
  have hu : P.proj a u.val ∈ C :=
    (PointedDomain.continuous_proj P a).mapsTo_connectedComponent x u.property
  exact ⟨P.proj a u.val,hu,Prod.ext (ep a u.val) (eq a u.val)⟩

include s in
theorem necessary : ClassNumbers ∧ ∃ A : Seed, A.Bound := by
  have small (D : Datum) : ∃ K : D.Level, DefinedOver.LevelNeat K.val := by
    obtain ⟨K,h,_⟩ := QGrp.exists_small_neat (G := D.P) Filter.univ_mem
    exact ⟨K,h⟩
  choose K nk using small
  let P (D) := s.S D (K D)
  have charts (D) : Charted (P D) := charted_neat _ (nk D)
  have imm (D : Datum) (a : D.P.af) (x : D.X) (u : ↥(connectedComponent x)) :
      HolImmersionAt (spaceHomeo (P D) ∘ sheet (K D) a x) u := by
    have j := HolIsoAt.subtype_val (p := u) ((D.component_open x).mem_nhds u.property)
    have i := (lift_local (P D) a u.val id (charts D a u.val)).2
    exact (i.comp j).holImmersionAt
  let A : Seed :=
    { level := K, target := fun D => (P D).carrier, varInst := fun D => (P D).varInst
      smooth := fun D => (charts D).smooth, qp := fun D => (P D).qp
      f := fun D => spaceHomeo (P D), proper := fun D => (spaceHomeo (P D)).isProperMap
      immersion := imm }
  refine ⟨fun D => ⟨K D,adelic_of_model (P D)⟩,A,?_⟩
  intro D E f r a x d dx
  exact system_pair s (K D) (K E) f r a x d dx

end JSP1045.PinkBridge
open JSP1045.PinkBridge
#print axioms system_pair
#print axioms necessary
