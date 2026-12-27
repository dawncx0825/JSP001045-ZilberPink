import JSP1045.PinkBranchMap

/-! At the two ends of a Hecke correspondence the representatives can
change independently. Absorb both changes into a single rational datum map. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology Filter OAI.AlgebraicGeometry.ZilberPink AG Pink
open OAI.NumberTheory.Transcendence Groups Analytic
variable {B : Branches}

theorem BranchBound.reference (h : BranchBound B) : ∃ R : Reference, R.Bound := by
  let P (D : Datum) := (partition B D).some
  choose A ha using fun D => (P D).joined h
  refine ⟨⟨fun D => (P D).J,A⟩,?_⟩
  intro D E f r a x d dx
  let b := f.φ.af a * r
  obtain ⟨i,g,gi,eg⟩ := (P D).identify a x
  obtain ⟨k,l,lk,el⟩ := (P E).identify b (f.map x)
  obtain ⟨p,mp,ep⟩ := ha D i
  obtain ⟨q,mq,eq⟩ := ha E k
  let m := (P D).m i
  let n := (P E).m k
  let t := D.rationalLift g
  let y : m.dom := ⟨t • x,gi⟩
  let j := (Datum.Hom.shift (D := E) l).comp (f.comp (Datum.Hom.shift (D := D) g⁻¹))
  have e (u : D.X) : j.map (t • u) = E.rationalLift l • f.map u := by
    change _ • f.map (D.rationalLift g⁻¹ • D.rationalLift g • u) = _
    rw [map_inv,inv_smul_smul]
  have hy : j.map y.val ∈ connectedComponent n.p := (e x).symm ▸ lk
  let J : m.Hom n := j.toPointedDomain y hy
  have iso : HolIsoAt (fun u : D.X => t • u) x :=
    ⟨D.hol_act t x,(fun u => t⁻¹ • u), D.hol_act t⁻¹ _,
      .of_forall (fun u => inv_smul_smul t u),.of_forall (fun u => smul_inv_smul t u)⟩
  have dy : HasDim y d :=
    (hasDim_subtype ((D.component_open m.p).mem_nhds y.property)).mpr (iso.hasDim_iff.mp dx)
  refine (dimZ_mono ?_).trans ((dimZ_image_le ((mp.comp morph_fst).prodMk (mq.comp morph_snd)) _).trans
    (h J y d dy))
  rintro _ ⟨u,rfl⟩
  have ct : Continuous (fun u : D.X => t • u) := continuous_iff_continuousAt.mpr fun u => (D.hol_act t u).continuousAt
  have hv : t • u.val ∈ connectedComponent m.p := by
    rw [connectedComponent_eq y.property]
    exact ct.mapsTo_connectedComponent x u.property
  let v : m.dom := ⟨_,hv⟩
  refine ⟨_,mem_range_self v,Prod.ext ?_ ?_⟩
  · exact (ep v).symm.trans (congrArg (A D).f (eg u.val).symm)
  · have eu : (P E).π k (J.onDom v) = proj E (P E).J b (f.map u.val) := by
      change proj E _ _ (j.map (t • u.val)) = _
      rw [e,el]
    exact (eq (J.onDom v)).symm.trans (congrArg (A E).f eu)

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.BranchBound.reference
