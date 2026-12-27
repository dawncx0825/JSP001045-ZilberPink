import JSP1045.PinkClassNumber
import JSP1045.PinkPullCoordinates

/-! One finite adelic class set suffices for every level. Its product with
the real component set gives all connected components of the double quotient. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology OAI.AlgebraicGeometry.ZilberPink AG Pink
open OAI.NumberTheory.Transcendence Groups
variable {D : Datum} {K : D.Level}

theorem AdelicFinite.changeLevel (h : AdelicFinite K) (J : D.Level) : AdelicFinite J := by
  obtain ⟨s,fs,hs⟩ := h
  let U (k : K.val) := {b : D.P.af | k.val⁻¹ * b ∈ J.val}
  have op (k) : IsOpen (U k) :=
    J.property.2.preimage (continuous_const.mul continuous_id)
  obtain ⟨T,hT⟩ := K.property.1.elim_finite_subcover U op (by
    intro b hb
    exact mem_iUnion.mpr ⟨⟨b,hb⟩,by simp [U]⟩)
  have : Finite s := fs
  let b (t : s × ↥T) := t.1.val * t.2.val.val
  refine ⟨range b,finite_range b,fun a => ?_⟩
  obtain ⟨c,hc,g,hg⟩ := hs a
  obtain ⟨k,hk,e⟩ := mem_iUnion₂.mp (hT hg)
  refine ⟨_,mem_range_self ((⟨c,hc⟩,⟨k,hk⟩) : s × ↥T),g,?_⟩
  change k.val⁻¹ * (c⁻¹ * D.P.diag g * a) ∈ J.val at e
  simpa only [b,mul_inv_rev,mul_assoc] using e

theorem finite_double_iff (hd : (range (connectedComponent : D.X → Set D.X)).Finite) :
    (range (connectedComponent : Double D K → Set (Double D K))).Finite ↔ AdelicFinite K := by
  let S := range (connectedComponent : Double D K → Set (Double D K))
  have eq (a : D.P.af) (x : D.X) : connectedComponent (proj D K a x) = range (sheet K a x) := by
    have : ConnectedSpace ↥(connectedComponent x) := (PointedDomain.mk D x).connected
    have cl : IsClopen (range (sheet K a x)) :=
      ⟨sheet_closed K a x,(sheet_open K a x).isOpen_range⟩
    have hz : proj D K a x ∈ range (sheet K a x) := ⟨⟨x,mem_connectedComponent⟩,rfl⟩
    exact Set.Subset.antisymm (cl.connectedComponent_subset hz)
      ((isConnected_range (sheet_continuous K a x)).2.subset_connectedComponent hz)
  constructor
  · intro fs
    have : Finite S := fs
    have reps (i : S) : ∃ a x, range (sheet K a x) = i.val := by
      obtain ⟨z,hz⟩ := i.property
      obtain ⟨⟨a,x⟩,rfl⟩ := (quotient D K).surjective z
      exact ⟨a,x,(eq a x).symm.trans hz⟩
    choose a x e using reps
    obtain ⟨u,_⟩ := D.good
    refine ⟨range a,finite_range a,fun b => ?_⟩
    let i : S := ⟨connectedComponent (proj D K b u),mem_range_self _⟩
    have hz : proj D K b u ∈ range (sheet K (a i) (x i)) := by rw [e]; exact mem_connectedComponent
    obtain ⟨v,hv⟩ := hz
    obtain ⟨g,_,hg⟩ := (proj_eq K u v.val b (a i)).mp hv.symm
    exact ⟨_,mem_range_self i,g,hg⟩
  · rintro ⟨s,fs,hs⟩
    let T := range (connectedComponent : D.X → Set D.X)
    have : Finite T := hd
    have : Finite s := fs
    choose x hx using (fun i : T => i.property)
    let F (i : s × ↥T) := range (sheet K i.1.val (x i.2))
    refine (finite_range F).subset ?_
    rintro _ ⟨z,rfl⟩
    obtain ⟨⟨a,u⟩,rfl⟩ := (quotient D K).surjective z
    obtain ⟨b,hb,g,hg⟩ := hs a
    let v := D.rationalLift g • u
    let j : T := ⟨connectedComponent v,mem_range_self v⟩
    have hv : v ∈ connectedComponent (x j) := by rw [hx]; exact mem_connectedComponent
    have he := (proj_eq K u v a b).mpr ⟨g,rfl,hg⟩
    refine ⟨(⟨b,hb⟩,j),?_⟩
    change range (sheet K b (x j)) = connectedComponent (proj D K a u)
    rw [he,← eq]
    apply connectedComponent_eq
    rw [eq]
    exact ⟨⟨v,hv⟩,rfl⟩

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.AdelicFinite.changeLevel
#print axioms JSP1045.PinkBridge.finite_double_iff
