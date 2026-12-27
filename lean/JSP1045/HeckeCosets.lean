import JSP1045.HeckeTarget
import OAI.AlgebraicGeometry.ZilberPink.Pink.AdelicMaps
import OAI.NumberTheory.Transcendence.Groups.Arith.Levels

/-! Images under the whole Hecke correspondence at a fixed adelic level.
A translate is computed before passing to the quotient. The right cosets
of the level in the double coset give a finite union of these images. -/
noncomputable section
set_option maxHeartbeats 490000
namespace JSP1045.Hecke
open OAI.AlgebraicGeometry.ZilberPink AG Pink
open OAI.NumberTheory.Transcendence Groups Set
variable (s : Pink.System) {D E : Datum} (K : D.Level)

/-- One adelic translate of the full subdatum image. -/
def translate (f : E.Hom D) (r : D.P.af) : Set (s.S D K) :=
  {z | ∃ b x, (s.S D K).proj (f.φ.af b * r) (f.map x) = z}

/-- Take all representatives in the double quotient, then multiply by r. -/
def correspondence (r : D.P.af) (Z : Set (s.S D K)) : Set (s.S D K) :=
  {z | ∃ a x, (s.S D K).proj a x ∈ Z ∧ (s.S D K).proj (a * r) x = z}

lemma proj_right {a b : D.P.af} (h : b⁻¹ * a ∈ K.val) (x : D.X) :
    (s.S D K).proj a x = (s.S D K).proj b x :=
  ((s.S D K).proj_eq ..).mpr ⟨1, by simp, by simpa using h⟩

lemma translate_eq {a b : D.P.af} (h : b⁻¹ * a ∈ K.val) (f : E.Hom D) :
    translate s K f a = translate s K f b := by
  have eq (u : E.P.af) (x : E.X) :
      (s.S D K).proj (f.φ.af u * a) (f.map x) =
        (s.S D K).proj (f.φ.af u * b) (f.map x) :=
    proj_right s K (by simpa [mul_assoc] using h) _
  ext z
  simp only [translate,mem_setOf_eq,eq]

theorem double_coset_image (f : E.Hom D) (r : D.P.af) :
    correspondence s K r (translate s K f 1) =
      ⋃ k : K.val, translate s K f (k.val * r) := by
  ext z
  constructor
  · rintro ⟨a,x,⟨b,y,h⟩,rfl⟩
    rw [mul_one] at h
    obtain ⟨g,gy,hk⟩ := ((s.S D K).proj_eq ..).mp h
    let k : K.val := ⟨_,K.val.inv_mem hk⟩
    refine mem_iUnion.mpr ⟨k,b,y,((s.S D K).proj_eq ..).mpr ⟨g,gy,?_⟩⟩
    change (a*r)⁻¹ * D.P.diag g * (f.φ.af b * ((a⁻¹ * D.P.diag g * f.φ.af b)⁻¹ * r)) ∈ K.val
    have t : (a*r)⁻¹ * D.P.diag g * (f.φ.af b * ((a⁻¹ * D.P.diag g * f.φ.af b)⁻¹ * r)) = 1 := by group
    exact t.symm ▸ K.val.one_mem
  · intro hz
    obtain ⟨k,b,y,rfl⟩ := mem_iUnion.mp hz
    refine ⟨f.φ.af b * k.val, f.map y, ⟨b,y,?_⟩,by rw [mul_assoc]⟩
    rw [mul_one]
    exact (proj_right s K (by simpa using k.property) _).symm

theorem finite_translates (f : E.Hom D) (r : D.P.af) :
    (range fun k : K.val => translate s K f (k.val * r)).Finite := by
  let U (k : K.val) := {a : D.P.af | (k.val*r)⁻¹ * (a*r) ∈ K.val}
  have op (k) : IsOpen (U k) :=
    K.property.2.preimage (show Continuous (fun a : D.P.af => (k.val*r)⁻¹ * (a*r)) by
      exact continuous_const.mul (continuous_id.mul continuous_const))
  obtain ⟨T,hT⟩ := K.property.1.elim_finite_subcover U op (by
    intro a ha
    exact mem_iUnion.mpr ⟨⟨a,ha⟩,by simp [U]⟩)
  apply (T.finite_toSet.image (fun k : K.val => translate s K f (k.val * r))).subset
  rintro _ ⟨k,rfl⟩
  obtain ⟨u,hu,hu'⟩ := mem_iUnion₂.mp (hT k.property)
  exact ⟨u,hu,(translate_eq s K hu' f).symm⟩

lemma range_fromSub (e : FromSub D K) :
    range (e.map s) = translate s K e.f e.r := by
  ext z
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨⟨b,x⟩,rfl⟩ := (s.S e.D e.K).quotient.surjective v
    exact ⟨b,x,by rw [Function.uncurry,FromSub.map,Function.comp_apply,s.map_proj,s.hecke_proj]⟩
  · rintro ⟨b,x,rfl⟩
    exact ⟨(s.S e.D e.K).proj b x,by rw [FromSub.map,Function.comp_apply,s.map_proj,s.hecke_proj]⟩

/-- The admissible two levels can be chosen for every embedded subdatum
and every element of the finite adelic group. -/
theorem translate_range (f : E.Hom D) (hf : f.Emb) (r : D.P.af) :
    ∃ e : FromSub D K, e.D = E ∧ translate s K f r = range (e.map s) := by
  let T : D.Level := ⟨_,K.property.conj r⁻¹⟩
  let L := E.P.rational.standardLevel
  let H := L ⊓ T.val.comap f.φ.afHom
  have hl : DefinedOver.IsLevel L := E.P.rational.isLevel_standard
  have op : IsOpen (H : Set E.P.af) := hl.2.inter (T.property.2.preimage f.φ.continuous_af)
  have cp : IsCompact (H : Set E.P.af) :=
    hl.1.of_isClosed_subset (H.isClosed_of_isOpen op) (fun _ h => h.1)
  have ht : ∀ k ∈ T.val, r⁻¹ * k * r ∈ K.val := by
    intro k hk
    change r⁻¹ * k * r⁻¹⁻¹ ∈ K.val at hk
    rwa [inv_inv] at hk
  let e : FromSub D K := ⟨E,⟨H,cp,op⟩,T,f,hf,r,fun _ h => h.2,ht⟩
  exact ⟨e,rfl,(range_fromSub s K e).symm⟩

end JSP1045.Hecke
#print axioms JSP1045.Hecke.double_coset_image
#print axioms JSP1045.Hecke.finite_translates
#print axioms JSP1045.Hecke.translate_range
