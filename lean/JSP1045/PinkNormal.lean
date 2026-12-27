import JSP1045.PinkNeat
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-! Normal neat refinement and finite transformations of the actual
double quotient. No freeness of the coarse action is imposed. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology OAI.AlgebraicGeometry.ZilberPink Pink
open OAI.NumberTheory.Transcendence Groups
variable {D : Datum} {J K : D.Level}

def Stable (J K : D.Level) : Prop :=
  ∀ k : K.val, ∀ t ∈ J.val, k.val⁻¹ * t * k.val ∈ J.val

theorem shrink_normal (K : D.Level) (C : D.Level) :
    ∃ J : D.Level, DefinedOver.LevelNeat J.val ∧ J.val ≤ K.val ∧ J.val ≤ C.val ∧ Stable J K := by
  obtain ⟨B,hB,hc⟩ := QGrp.exists_small_neat C.nhds
  let W := (Subtype.val : K.val → D.P.af) ⁻¹' (B.val : Set D.P.af)
  have hw : IsClopen W :=
    ⟨(B.val.isClosed_of_isOpen B.property.2).preimage continuous_subtype_val,
     B.property.2.preimage continuous_subtype_val⟩
  let : CompactSpace K.val := isCompact_iff_compactSpace.mp K.property.1
  obtain ⟨N,hn⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    hw (show (1 : K.val) ∈ W from B.val.one_mem)
  let H := N.toSubgroup.map K.val.subtype
  have ho : IsOpen (H : Set D.P.af) :=
    K.property.2.isOpenMap_subtype_val _ N.toOpenSubgroup.isOpen
  have hk : H ≤ K.val := by
    rintro _ ⟨g,_,rfl⟩
    exact g.property
  have hb : H ≤ B.val := by
    rintro _ ⟨g,hg,rfl⟩
    exact hn hg
  let J : D.Level := ⟨H,K.property.1.of_isClosed_subset (H.isClosed_of_isOpen ho) hk,ho⟩
  refine ⟨J,fun a => (hB a).mono ?_,hk,fun _ ht => hc (hb ht),?_⟩
  · intro g hg
    obtain ⟨e,he⟩ := DefinedOver.mem_levelAt.mp hg
    exact DefinedOver.mem_levelAt.mpr ⟨e,hb he⟩
  · rintro k _ ⟨g,hg,rfl⟩
    refine ⟨k⁻¹ * g * k,?_,rfl⟩
    have t := N.isNormal'.conj_mem g hg k⁻¹
    rw [inv_inv] at t
    exact t

def shift (hs : Stable J K) (k : K.val) : Double D J → Double D J :=
  Quotient.lift (fun z => proj D J (z.1 * k.val) z.2) (by
    rintro ⟨a,x⟩ ⟨b,y⟩ ⟨g,hg,hk⟩
    refine (proj_eq J x y (a*k.val) (b*k.val)).mpr ⟨g,hg,?_⟩
    change b⁻¹ * D.P.diag g * a ∈ J.val at hk
    simpa only [mul_inv_rev,mul_assoc] using hs k _ hk)

theorem shift_continuous (hs : Stable J K) (k : K.val) : Continuous (shift hs k) := by
  apply (quotient D J).continuous_iff.mpr
  exact (quotient D J).continuous.comp
    ((continuous_fst.mul continuous_const).prodMk continuous_snd)

theorem shift_mul (hs : Stable J K) (k l : K.val) :
    shift hs l ∘ shift hs k = shift hs (k*l) := by
  funext z
  obtain ⟨⟨a,x⟩,rfl⟩ := (quotient D J).surjective z
  change proj D J (a*k.val*l.val) x = proj D J (a*(k.val*l.val)) x
  rw [mul_assoc]

theorem shift_one (hs : Stable J K) : shift hs 1 = id := by
  funext z
  obtain ⟨⟨a,x⟩,rfl⟩ := (quotient D J).surjective z
  change proj D J (a*1) x = proj D J a x
  rw [mul_one]

theorem finite_shifts (hs : Stable J K) : (range (shift hs)).Finite := by
  let U (k : K.val) := {b : D.P.af | k.val⁻¹ * b ∈ J.val}
  have op (k) : IsOpen (U k) :=
    J.property.2.preimage (continuous_const.mul continuous_id)
  obtain ⟨T,hT⟩ := K.property.1.elim_finite_subcover U op (by
    intro b hb
    exact mem_iUnion.mpr ⟨⟨b,hb⟩,by simp [U]⟩)
  apply (T.finite_toSet.image (shift hs)).subset
  rintro _ ⟨b,rfl⟩
  obtain ⟨k,hk,hj⟩ := mem_iUnion₂.mp (hT b.property)
  refine ⟨k,hk,?_⟩
  funext z
  obtain ⟨⟨a,x⟩,rfl⟩ := (quotient D J).surjective z
  apply Eq.symm
  refine (proj_eq J x x (a*b.val) (a*k.val)).mpr ⟨1,by simp,?_⟩
  change k.val⁻¹ * b.val ∈ J.val at hj
  simpa only [map_one,mul_one,mul_inv_rev,mul_assoc,inv_mul_cancel_left] using hj

theorem orbit_iff (h : J.val ≤ K.val) (hs : Stable J K) (z w : Double D J) :
    forgetLevel h z = forgetLevel h w ↔ ∃ k : K.val, shift hs k w = z := by
  obtain ⟨⟨a,x⟩,rfl⟩ := (quotient D J).surjective w
  constructor
  · intro e
    obtain ⟨T,hT⟩ := finite_sheets h
    have hz : z ∈ (forgetLevel h) ⁻¹' {proj D K a x} := e
    rw [hT] at hz
    obtain ⟨k,_,hk⟩ := hz
    exact ⟨k,hk⟩
  · rintro ⟨k,rfl⟩
    change proj D K (a*k.val) x = proj D K a x
    exact (proj_eq K ..).mpr ⟨1,by simp,by simp⟩

theorem finite_neat_quotient (K : D.Level) :
    ∃ (J : D.Level) (_ : DefinedOver.LevelNeat J.val) (q : Double D J → Double D K)
      (t : K.val → Double D J → Double D J),
      IsQuotientMap q ∧ (∀ a x, q (proj D J a x) = proj D K a x) ∧
      (range t).Finite ∧ (∀ k, Continuous (t k)) ∧ t 1 = id ∧
      (∀ k l, t l ∘ t k = t (k*l)) ∧
      ∀ z w, q z = q w ↔ ∃ k, t k w = z := by
  obtain ⟨J,hJ,h,_,hs⟩ := shrink_normal K K
  exact ⟨J,hJ,forgetLevel h,shift hs,forget_quotient h,fun _ _ => rfl,finite_shifts hs,
    shift_continuous hs,shift_one hs,shift_mul hs,orbit_iff h hs⟩

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.finite_neat_quotient
