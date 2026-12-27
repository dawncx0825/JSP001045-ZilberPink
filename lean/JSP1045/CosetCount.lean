import JSP1045.RankComparison
import OAI.AlgebraicGeometry.ZilberPink.AG.QConj
import OAI.AlgebraicGeometry.ZilberPink.AG.Prod
import OAI.NumberTheory.Transcendence.Groups.RSys.Rational

/-! Countability of the torsion cosets, and their descent when the
ambient group and its addition have a model over the algebraic numbers. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
attribute [local instance] expTheory

theorem countable_rational_subspaces (n : Type) [Fintype n] :
    {S : Submodule ℂ (n → ℂ) | DefinedOver ℚ (SetLike.coe S)}.Countable := by
  classical
  let F (m : ℕ) (A : Matrix n (Fin m) ℚ) := (A.map (algebraMap ℚ ℂ)).mulVecLin.range
  have h : ∀ m, (range (F m)).Countable := by
    intro m
    have : Countable (Matrix n (Fin m) ℚ) := inferInstanceAs (Countable (n → Fin m → ℚ))
    exact countable_range _
  apply (countable_iUnion h).mono
  intro S hS
  obtain ⟨A,hr,_,he⟩ := (show DefinedOver ℚ (SetLike.coe S) from hS).exists_minj_range
    (Fintype.card_fin _).symm
  obtain ⟨B,rfl⟩ := isRationalPoint_matrix_iff_range.mp hr
  exact mem_iUnion.mpr ⟨_,B,he⟩

variable {G : AGp (Sp ℂ)} (d : G.SemiData)

theorem countable_torsion_points :
    {t : Points d | ∃ m : ℕ, 0 < m ∧ m • t = 0}.Countable := by
  let l := G.lattice (Sp.pt (.id ℂ))
  have : Countable ↥l := lattice_countable G
  let f (a : ℕ × ↥l) := expG d ((a.1 : ℂ)⁻¹ • a.2.val)
  apply (countable_range f).mono
  rintro t ⟨m,hm,ht⟩
  have surj : Function.Surjective (expG d) := (good d).exp_surjective (Sp.pt (.id ℂ))
  obtain ⟨u,rfl⟩ := surj t
  have h : m • u ∈ l := by
    change expG d (m • u) = 0
    rw [map_nsmul,ht]
  refine ⟨(m,⟨_,h⟩),?_⟩
  change expG d ((m : ℂ)⁻¹ • (m • u)) = expG d u
  rw [← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm.ne')]

theorem countable_connected_subgroups :
    {B : Set (Points d) | ∃ H : AddSubgroup (Points d), B = (H : Set (Points d)) ∧
      ZC B ∧ @IsConnected _ (zar (Points d)) B}.Countable := by
  let P := BettiFrame.data d
  let F := fun S : Submodule ℂ (BettiFrame.Index G → ℂ) =>
    expG d '' (S.map P.period : Set (LieG G))
  refine ((countable_rational_subspaces _).image F).mono ?_
  rintro _ ⟨H,rfl,hc,hk⟩
  obtain ⟨L,hh,he,hd⟩ := lie_image d H hc (connected_subgroup_zi d H hc hk)
  obtain ⟨S,hS⟩ := subgroup_periods d H hc hk L hh he hd
  refine ⟨S,hS.rat,?_⟩
  change expG d '' (S.map (BettiFrame.data d).period : Set (LieG G)) = _
  rw [hS.period_eq]
  exact Subset.antisymm (image_subset_iff.mpr he) hh

theorem countable_torsionCoset : {T | torsionCoset d T}.Countable := by
  apply (((countable_connected_subgroups d).prod (countable_torsion_points d)).image
    (fun p => (fun x => x + p.2) '' p.1)).mono
  rintro _ ⟨H,hc,hk,t,ht,rfl⟩
  exact ⟨(H,t),⟨⟨H,rfl,hc,hk⟩,ht⟩,rfl⟩

theorem countable_atypical (Y : Set (Points d)) :
    {W | Atypical (torsionCoset d) Y W}.Countable := by
  have : Countable {T | torsionCoset d T} := (countable_torsionCoset d).to_subtype
  refine (countable_iUnion (fun T : {T | torsionCoset d T} =>
    (finite_comp (Y ∩ T.val)).countable)).mono ?_
  rintro W ⟨T,hT,hc,_⟩
  exact mem_iUnion.mpr ⟨⟨T,hT⟩,hc⟩

theorem countable_maximal_atypical (Y : Set (Points d)) :
    {W | Maximal (Atypical (torsionCoset d) Y) W}.Countable :=
  (countable_atypical d Y).mono (fun _ h => h.1)

/-- In a countable conjugation-stable family of irreducible closed sets,
every member descends individually. Pick a conjugate of maximum dimension
to avoid any appeal to a chosen projective embedding or Chow coordinates. -/
theorem defined_of_countable_family {X : Type} [Var X] [QForm X] {C : Set (Set X)}
    (hc : C.Countable) (hz : ∀ Z ∈ C, ZC Z) (hi : ∀ Z ∈ C, ZI Z)
    {T : Set X} (h : ∀ σ : QGal, qconj σ '' T ∈ C) : Defined T := by
  let A := range (fun σ : QGal => qconj σ '' T)
  have su : A ⊆ C := by rintro _ ⟨σ,rfl⟩; exact h σ
  have ha := hc.mono su
  have da : Defined (⋃₀ A) := by
    intro σ x hx
    obtain ⟨_,⟨τ,rfl⟩,y,hy,rfl⟩ := mem_sUnion.mp hx
    exact mem_sUnion.mpr ⟨_,mem_range_self (f := fun ρ : QGal => qconj ρ '' T) (σ*τ),
      y,hy,qconj_mul σ τ y⟩
  obtain ⟨D,hd,gd,ed⟩ := CountableZCUnion.descend
    (show CountableZCUnion (⋃₀ A) from ⟨A,ha,fun Z hZ => hz Z (su hZ),rfl⟩) da
  have : Countable D := hd.to_subtype
  have : Countable A := ha.to_subtype
  have nA : A.Nonempty := range_nonempty _
  have bd : BddAbove (dimZ '' A) := by
    refine ⟨dimZ (univ : Set X),?_⟩
    rintro _ ⟨Z,_,rfl⟩
    exact dimZ_mono (subset_univ _)
  obtain ⟨Z,hZ,mx⟩ := Nat.sSup_mem (nA.image dimZ) bd
  have iz := hi Z (su hZ)
  have cz := hz Z (su hZ)
  obtain ⟨W,sw⟩ := iz.subset_iUnion_countable cz.zk (fun w : D => (gd w w.property).1)
    (by rw [← sUnion_eq_iUnion,ed]; exact subset_sUnion_of_mem hZ)
  obtain ⟨cw,iw,dw⟩ := gd W W.property
  obtain ⟨B,sb⟩ := iw.subset_iUnion_countable cw.zk (fun b : A => hz b (su b.property))
    (by rw [← sUnion_eq_iUnion,← ed]; exact subset_sUnion_of_mem W.property)
  have le : dimZ B.val ≤ dimZ Z := by
    rw [mx]
    exact le_csSup bd (mem_image_of_mem dimZ B.property)
  have eq : Z = W.val := iw.eq_of_dimZ iz.nonempty cz sw ((dimZ_mono sb).trans le)
  have dz : Defined Z := eq.symm ▸ dw
  obtain ⟨σ,rfl⟩ := hZ
  have e := dz.qconj_image σ⁻¹
  rw [image_image] at e
  have e' : T = qconj σ '' T := by simpa using e
  rw [e']
  exact dz

variable [QForm (Points d)]
variable (ha : QMorph (fun p : Points d × Points d => p.1 + p.2))

include ha in
theorem torsionCoset_qconj {T : Set (Points d)} (h : torsionCoset d T) (σ : QGal) :
    torsionCoset d (qconj σ '' T) := by
  have add (x y : Points d) : qconj σ (x + y) = qconj σ x + qconj σ y := by
    simpa only [qconj_prodMk] using ha.qconj_apply σ (x,y)
  let g : Points d →+ Points d := {
    toFun := qconj σ
    map_add' := add
    map_zero' := by
      have e := add 0 0
      rw [zero_add] at e
      exact (add_left_cancel (show qconj σ (0 : Points d) + qconj σ 0 = qconj σ 0 + 0 by
        rw [← e,add_zero])) }
  obtain ⟨H,hc,hk,t,⟨m,hm,ht⟩,rfl⟩ := h
  refine ⟨H.map g,?_,?_,g t,⟨m,hm,by rw [← map_nsmul,ht,map_zero]⟩,?_⟩
  · change ZC (qconj σ '' (H : Set (Points d)))
    have eq := zcl_qconj σ (H : Set (Points d))
    rw [hc.zcl_eq] at eq
    exact eq ▸ zc_zcl
  · let := zar (Points d)
    exact IsConnected.image hk (qconj σ) (zcontinuous_qconj σ).continuousOn
  · change g '' ((fun x => x + t) '' (H : Set (Points d))) =
      (fun x => x + g t) '' (g '' (H : Set (Points d)))
    simp only [image_image,map_add]

include ha in
theorem torsionCoset_defined {T : Set (Points d)} (h : torsionCoset d T) : Defined T := by
  refine defined_of_countable_family (countable_torsionCoset d) (fun _ => coset_closed d)
    ?_ (torsionCoset_qconj d ha h)
  rintro _ ⟨H,hc,hk,t,_,rfl⟩
  exact (connected_subgroup_zi d H hc hk).image (translate_morph d t)

include ha in
theorem atypical_defined {Y W : Set (Points d)} (dy : Defined Y)
    (hw : Atypical (torsionCoset d) Y W) : Defined W := by
  obtain ⟨_,ht,hc,_⟩ := hw
  exact hc.defined (dy.inter (torsionCoset_defined d ha ht))

end JSP1045
