import JSP1045.PinkNeat
import JSP1045.PinkNormal

/-! From algebraic maps at neat levels and single-level covers to all
change-of-level graphs. The two covering neat levels need not match. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology OAI.AlgebraicGeometry.ZilberPink AG Pink
open OAI.NumberTheory.Transcendence Groups

abbrev NeatModels := ∀ (D : Datum) (K : D.Level), DefinedOver.LevelNeat K.val → Pink.Space D K

def NeatMaps (N : NeatModels) : Prop :=
  ∀ {D E : Datum} (J : D.Level) (L : E.Level)
    (nj : DefinedOver.LevelNeat J.val) (nl : DefinedOver.LevelNeat L.val)
    (f : D.Hom E) (r : E.P.af),
    (∀ k ∈ J.val, r⁻¹ * f.φ.af k * r ∈ L.val) →
    ∃ g : N D J nj → N E L nl, Morph g ∧
      ∀ a x, g ((N D J nj).proj a x) = (N E L nl).proj (f.φ.af a * r) (f.map x)

def Covers (N : NeatModels) (S : Models) : Prop :=
  ∀ (D : Datum) (K : D.Level), ∃ (J : D.Level) (nj : DefinedOver.LevelNeat J.val)
    (u : N D J nj → S D K), Morph u ∧
      ∀ a x, u ((N D J nj).proj a x) = (S D K).proj a x

variable {N : NeatModels} {S : Models} {D E : Datum}

/-- Every model identifies canonically with the topological double quotient. -/
def spaceHomeo {J : D.Level} (A : Pink.Space D J) : Double D J ≃ₜ A := by
  let u : Double D J → A := Quotient.lift (Function.uncurry A.proj) (by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    exact (A.proj_eq x y a b).mpr h)
  have hq : IsQuotientMap u :=
    IsQuotientMap.of_comp_isQuotientMap (quotient D J) A.quotient
  have hi : Function.Injective u := by
    intro z w
    obtain ⟨⟨a,x⟩,rfl⟩ := (quotient D J).surjective z
    obtain ⟨⟨b,y⟩,rfl⟩ := (quotient D J).surjective w
    exact fun h => (proj_eq J x y a b).mpr ((A.proj_eq x y a b).mp h)
  exact (isHomeomorph_iff_isQuotientMap_injective.mpr ⟨hq,hi⟩).homeomorph u

theorem spaceHomeo_proj {J : D.Level} (A : Pink.Space D J) (a x) :
    spaceHomeo A (proj D J a x) = A.proj a x := rfl

theorem NeatMaps.hecke (H : NeatMaps N) (J L : D.Level)
    (nj : DefinedOver.LevelNeat J.val) (nl : DefinedOver.LevelNeat L.val)
    (r : D.P.af) (h : ∀ k ∈ J.val, r⁻¹ * k * r ∈ L.val) :
    ∃ g : N D J nj → N D L nl, Morph g ∧
      ∀ a x, g ((N D J nj).proj a x) = (N D L nl).proj (a * r) x := by
  have hh : ∀ k ∈ J.val, r⁻¹ * D.P.id.af k * r ∈ L.val := by
    simpa only [QGrp.id_af] using h
  obtain ⟨g,mg,eg⟩ := H J L nj nl (Datum.Hom.id D) r hh
  refine ⟨g,mg,?_⟩
  change ∀ a x, g ((N D J nj).proj a x) = (N D L nl).proj (D.P.id.af a * r) x at eg
  simpa only [QGrp.id_af] using eg

/-- An actual shift transported to any compatible model is algebraic. -/
theorem NeatMaps.morph_shift (H : NeatMaps N) {J K : D.Level}
    (nj : DefinedOver.LevelNeat J.val) (hs : Stable J K) (k : K.val)
    (e : Double D J ≃ₜ N D J nj)
    (he : ∀ a x, e (proj D J a x) = (N D J nj).proj a x) :
    Morph (fun z => e (shift hs k (e.symm z))) := by
  obtain ⟨g,mg,eg⟩ := H.hecke J J nj nj k.val (hs k)
  apply mg.congr
  intro z
  obtain ⟨⟨a,x⟩,rfl⟩ := (N D J nj).quotient.surjective z
  change g ((N D J nj).proj a x) = e (shift hs k (e.symm ((N D J nj).proj a x)))
  rw [eg, ← he a x, e.symm_apply_apply]
  exact (he (a * k.val) x).symm

theorem NeatMaps.shift_on_model (H : NeatMaps N) {J K : D.Level}
    (nj : DefinedOver.LevelNeat J.val) (hs : Stable J K) (k : K.val) :
    Morph (fun z => spaceHomeo (N D J nj) (shift hs k ((spaceHomeo (N D J nj)).symm z))) :=
  H.morph_shift nj hs k _ (spaceHomeo_proj _)

/-- Cut both neat covering levels back to a common neat source. Chevalley's
theorem applies to the image even without any compatibility at the final levels. -/
theorem NeatMaps.image (H : NeatMaps N) (C : Covers N S) (K : D.Level) (L : E.Level)
    (f : D.Hom E) (r : E.P.af) :
    ZK (relation (S D K) fun a x => (S E L).proj (f.φ.af a * r) (f.map x)) := by
  obtain ⟨B,nb,u,mu,eu⟩ := C D K
  obtain ⟨A,na,v,mv,ev⟩ := C E L
  let T : E.Level := ⟨_,A.property.conj r⁻¹⟩
  let P : D.Level := B.cut f.φ T
  obtain ⟨J,nj,hc⟩ := QGrp.exists_small_neat P.nhds
  have hb : ∀ k ∈ J.val, (1 : D.P.af)⁻¹ * k * 1 ∈ B.val := by
    intro k hk
    simpa only [inv_one, one_mul, mul_one] using (show k ∈ B.val from (hc hk).1)
  have ha (k) (hk : k ∈ J.val) : r⁻¹ * f.φ.af k * r ∈ A.val := by
    have t := (hc hk).2
    change r⁻¹ * f.φ.af k * r⁻¹⁻¹ ∈ A.val at t
    rwa [inv_inv] at t
  obtain ⟨l,ml,el⟩ := H.hecke J B nj nb 1 hb
  obtain ⟨m,mm,em⟩ := H J A nj na f r ha
  have he (a x) : (u (l ((N D J nj).proj a x)), v (m ((N D J nj).proj a x))) =
      ((S D K).proj a x, (S E L).proj (f.φ.af a * r) (f.map x)) := by
    rw [el, mul_one, eu, em, ev]
  have eq : relation (S D K) (fun a x => (S E L).proj (f.φ.af a * r) (f.map x)) =
      (fun z => (u (l z), v (m z))) '' univ := by
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨a,x⟩,rfl⟩
      exact ⟨(N D J nj).proj a x, trivial, he a x⟩
    · rintro _ ⟨z,_,rfl⟩
      obtain ⟨⟨a,x⟩,rfl⟩ := (N D J nj).quotient.surjective z
      exact ⟨(a,x), (he a x).symm⟩
  rw [eq]
  exact zk_univ.image ((mu.comp ml).prodMk (mv.comp mm))

theorem graphs_of_neat (H : NeatMaps N) (C : Covers N S) : Graphs S where
  hecke D K L r _ := by
    have h := H.image C K L (Datum.Hom.id D) r
    change ZK (relation (S D K) fun a x => (S D L).proj (D.P.id.af a * r) x) at h
    simpa only [QGrp.id_af] using h
  map f K L _ := by
    simpa only [mul_one] using H.image C K L f 1

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.NeatMaps.morph_shift
#print axioms JSP1045.PinkBridge.graphs_of_neat
#print axioms JSP1045.PinkBridge.NeatMaps.shift_on_model
