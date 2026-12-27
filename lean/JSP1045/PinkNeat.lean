import JSP1045.PinkBridge
import OAI.AlgebraicGeometry.ZilberPink.Pink.InducedLevel

/-! Topological part of the change of level in Pink 9.24.
No Pink.Space, Pink.System or algebraization is an input here. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology OAI.AlgebraicGeometry.ZilberPink Pink
open OAI.NumberTheory.Transcendence Groups
variable {D E : Datum}

def forgetLevel {J K : D.Level} (h : J.val ≤ K.val) : Double D J → Double D K :=
  Quotient.lift (Function.uncurry (proj D K)) (by
    rintro ⟨a,x⟩ ⟨b,y⟩ ⟨g,hg,hk⟩
    exact (proj_eq K x y a b).mpr ⟨g,hg,h hk⟩)

theorem forget_quotient {J K : D.Level} (h : J.val ≤ K.val) :
    IsQuotientMap (forgetLevel h) :=
  IsQuotientMap.of_comp_isQuotientMap (quotient D J) (quotient D K)

/-- A uniform finite set of representatives covers every fibre, also at ramified points. -/
theorem finite_sheets {J K : D.Level} (h : J.val ≤ K.val) :
    ∃ T : Finset K.val, ∀ a x,
      (forgetLevel h) ⁻¹' {proj D K a x} =
        (fun k : K.val => proj D J (a*k.val) x) '' (T : Set K.val) := by
  let U (k : K.val) := {b : D.P.af | k.val⁻¹ * b ∈ J.val}
  have op (k) : IsOpen (U k) :=
    J.property.2.preimage (continuous_const.mul continuous_id)
  obtain ⟨T,hT⟩ := K.property.1.elim_finite_subcover U op (by
    intro b hb
    exact mem_iUnion.mpr ⟨⟨b,hb⟩,by simp [U]⟩)
  refine ⟨T,fun a x => Set.Subset.antisymm ?_ ?_⟩
  · intro z hz
    obtain ⟨⟨b,y⟩,rfl⟩ := (quotient D J).surjective z
    change proj D K b y = proj D K a x at hz
    obtain ⟨g,hg,hk⟩ := (proj_eq K y x b a).mp hz
    obtain ⟨k,hkt,hkj⟩ := mem_iUnion₂.mp (hT hk)
    refine ⟨k,hkt,Eq.symm ((proj_eq J y x b (a*k.val)).mpr ⟨g,hg,?_⟩)⟩
    change k.val⁻¹ * (a⁻¹ * D.P.diag g * b) ∈ J.val at hkj
    simpa only [mul_inv_rev,mul_assoc] using hkj
  · rintro _ ⟨k,_,rfl⟩
    change proj D K (a*k.val) x = proj D K a x
    exact (proj_eq K ..).mpr ⟨1,by simp,by simpa using k.property⟩

theorem finite_fibres {J K : D.Level} (h : J.val ≤ K.val) (z : Double D K) :
    ((forgetLevel h) ⁻¹' {z}).Finite := by
  obtain ⟨T,hT⟩ := finite_sheets h
  obtain ⟨⟨a,x⟩,rfl⟩ := (quotient D K).surjective z
  change ((forgetLevel h) ⁻¹' {proj D K a x}).Finite
  rw [hT]
  exact T.finite_toSet.image _

/-- Existence of the entire common-source diagram on the topological quotients. -/
theorem neat_span (K : D.Level) (L : E.Level) (f : D.Hom E) (r : E.P.af) :
    ∃ (J : D.Level) (_ : DefinedOver.LevelNeat J.val) (_ : J.val ≤ K.val)
      (u : Double D J → Double D K) (v : Double D J → Double E L),
      IsQuotientMap u ∧ (∀ z, (u ⁻¹' {z}).Finite) ∧ Continuous v ∧
      ∀ a x, u (proj D J a x) = proj D K a x ∧
        v (proj D J a x) = proj E L (f.φ.af a * r) (f.map x) := by
  let T : E.Level := ⟨_,L.property.conj r⁻¹⟩
  let C : D.Level := K.cut f.φ T
  obtain ⟨J,hJ,hc⟩ := QGrp.exists_small_neat C.nhds
  have h : J.val ≤ K.val := fun _ hk => (hc hk).1
  have hf (k) (hk : k ∈ J.val) : r⁻¹ * f.φ.af k * r ∈ L.val := by
    have t := (hc hk).2
    change r⁻¹ * f.φ.af k * r⁻¹⁻¹ ∈ L.val at t
    rwa [inv_inv] at t
  let v : Double D J → Double E L :=
    Quotient.lift (fun p => proj E L (f.φ.af p.1 * r) (f.map p.2)) (by
      rintro ⟨a,x⟩ ⟨b,y⟩ ⟨g,hg,hk⟩
      refine (proj_eq L (f.map x) (f.map y) (f.φ.af a*r) (f.φ.af b*r)).mpr
        ⟨f.φ.pts ℚ g,?_,?_⟩
      · change D.rationalLift g • x = y at hg
        rw [← hg, f.equivariant]
        rfl
      · change b⁻¹ * D.P.diag g * a ∈ J.val at hk
        simpa only [mul_inv_rev, f.φ.af_mul, f.φ.af_inv, f.φ.af_diag, mul_assoc] using hf _ hk)
  refine ⟨J,hJ,h,forgetLevel h,v,forget_quotient h,finite_fibres h,?_,fun _ _ => ⟨rfl,rfl⟩⟩
  apply (quotient D J).continuous_iff.mpr
  exact (quotient E L).continuous.comp
    (((f.φ.continuous_af.comp continuous_fst).mul continuous_const).prodMk
      (f.continuous.comp continuous_snd))

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.neat_span
#print axioms JSP1045.PinkBridge.finite_sheets
