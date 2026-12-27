import JSP1045.PinkSeed

/-! Upgrade the original definition of a system to full analytic agreement
on its own varieties, with no change of carrier or choice of coordinates. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology OAI.AlgebraicGeometry.ZilberPink AG Pink
open OAI.NumberTheory.Transcendence Groups Analytic

variable (s : Pink.System) {D E : Datum}

/-- Factor the composite through a conjugate target level. -/
theorem system_comp (J : D.Level) (L : E.Level) (f : D.Hom E) (r : E.P.af)
    (h : ∀ k ∈ J.val, r⁻¹ * f.φ.af k * r ∈ L.val) :
    ∃ g : s.S D J → s.S E L, Morph g ∧
      ∀ a x, g ((s.S D J).proj a x) = (s.S E L).proj (f.φ.af a * r) (f.map x) := by
  let T : E.Level := ⟨_,L.property.conj r⁻¹⟩
  have ht (k) (hk : k ∈ J.val) : f.φ.af k ∈ T.val := by
    change r⁻¹ * f.φ.af k * r⁻¹⁻¹ ∈ L.val
    rw [inv_inv]
    exact h k hk
  have tr (k) (hk : k ∈ T.val) : r⁻¹ * k * r ∈ L.val := by
    change r⁻¹ * k * r⁻¹⁻¹ ∈ L.val at hk
    rwa [inv_inv] at hk
  refine ⟨_,(s.morph_hecke E T L r tr).comp (s.morph_map f J T ht),fun a x => ?_⟩
  rw [s.map_proj,s.hecke_proj]

theorem system_projection {J K : D.Level} (h : J.val ≤ K.val) :
    ∃ q : s.S D J → s.S D K, ProperMorph q ∧ Function.Surjective q ∧
      ∀ a x, q ((s.S D J).proj a x) = (s.S D K).proj a x := by
  let P := s.S D J
  let Q := s.S D K
  let q := spaceHomeo Q ∘ forgetLevel h ∘ (spaceHomeo P).symm
  have eq (a x) : q (P.proj a x) = Q.proj a x := by
    change spaceHomeo Q (forgetLevel h ((spaceHomeo P).symm (spaceHomeo P (proj D J a x)))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  have hb : ∀ k ∈ J.val, (1 : D.P.af)⁻¹ * k * 1 ∈ K.val :=
    fun k hk => by simpa using h hk
  have mq : Morph q := by
    apply (s.morph_hecke D J K 1 hb).congr
    intro z
    obtain ⟨⟨a,x⟩,rfl⟩ := P.quotient.surjective z
    exact (s.hecke_proj D J K 1 hb a x).trans (by rw [mul_one]; exact (eq a x).symm)
  exact ⟨q,(properMorph_iff P.qp).mpr ⟨mq,(spaceHomeo Q).isProperMap.comp
      ((forget_all_proper h).comp (spaceHomeo P).symm.isProperMap)⟩,
    (spaceHomeo Q).surjective.comp ((forget_quotient h).surjective.comp
      (spaceHomeo P).symm.surjective),eq⟩

theorem all_stalks (D : Datum) (K : D.Level) :
    SheafAgreement (D := D) (s.S D K).proj := by
  obtain ⟨J,nj,h,_,hs⟩ := shrink_normal K K
  let N : NeatModels := fun D J _ => s.S D J
  have H : NeatMaps N := fun J L _ _ f r h => system_comp s J L f r h
  let P := s.S D J
  let A := modelAction H nj hs
  obtain ⟨q,pr,sur,eq⟩ := system_projection s h
  have ker (u v : P) : q u = q v ↔ ∃ k, A.t k v = u := by
    obtain ⟨⟨a,x⟩,rfl⟩ := P.quotient.surjective u
    obtain ⟨⟨b,y⟩,rfl⟩ := P.quotient.surjective v
    change q (P.proj a x) = q (P.proj b y) ↔ _
    rw [eq,eq,(s.S D K).proj_eq,← proj_eq K x y a b]
    change forgetLevel h (proj D J a x) = forgetLevel h (proj D J b y) ↔ _
    rw [orbit_iff h hs]
    apply exists_congr
    intro k
    let e := spaceHomeo P
    change _ ↔ e (shift hs k (e.symm (e (proj D J b y)))) = e (proj D J a x)
    rw [Homeomorph.symm_apply_apply,e.injective.eq_iff]
  have sh := (charted_neat P nj).orbit_sheaf A pr sur (s.S D K).normal ker
  have e : (fun a => q ∘ P.proj a) = (s.S D K).proj := funext fun a => funext (eq a)
  rw [← e]
  exact sh

end JSP1045.PinkBridge
open JSP1045.PinkBridge
#check all_stalks
#print axioms system_comp
#print axioms system_projection
#print axioms all_stalks
