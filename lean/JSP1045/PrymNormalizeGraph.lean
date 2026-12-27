import JSP1045.PrymNearInto
import JSP1045.PrymVanLocal
import JSP1045.PrymPointFixed

/-! Restriction to the second normalization component of a split cover
is exactly the forgetful map on relative cohomology. A class vanishing
off finitely many nodes therefore belongs to the graph part. -/
noncomputable section
set_option maxHeartbeats 340000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set Filter _root_.Topology
open OAI.NumberTheory.Transcendence Betti Cell Analytic

variable {T : Scheme.{0}} {X Y Z : SFT T} {t l : X ⟶ Y} {r : Z ⟶ X}
    (w : r ≫ t = r ≫ l) (d : Y ⟶ Y) (s : T.pt ℂ)

lemma second (ld : l ≫ d = t) (m : Bijective (pullB s ℚ 1 (cross w)))
    (x : (pair r).HB s ℚ 1) :
    pullH ℚ (l.an s) 1 (singleB s ℚ 1 Y (includePair w d s m x)) =
      singleB s ℚ 1 X (forgetB s ℚ 1 r x) := by
  obtain ⟨y,rfl⟩ := m.2 x
  have z : pullB s ℚ 1 (singleMap t) (forgetB s ℚ 1 t y) = 0 :=
    (exact_pullS_pullS _ _ (singleMap t) 1 _).mpr ⟨y,rfl⟩
  rw [includePair_pull,cross,forgetB_pairMap]
  change pullH ℚ (l.an s) 1 (singleB s ℚ 1 Y (forgetB s ℚ 1 t y -
    pullB s ℚ 1 (singleMap d) (forgetB s ℚ 1 t y))) = _
  rw [map_sub,singleB_pullB,singleB_pullB,map_sub,← pullH_comp_apply,
    ← SFT.comp_an,ld,← singleB_pullB,← singleB_pullB,z,map_zero,sub_zero]

variable {L : X.X.Line} {a : X.X.Raw} (D : DoubleCover L (a^2)) (ha : L.Reg a)

theorem right_into (x : (pair (glue D ha)).HB s ℚ 1) :
    pullH ℚ ((right D ha).an s) 1 (into D ha s x) =
      singleB s ℚ 1 X (forgetB s ℚ 1 (glue D ha) x) := by
  apply second (aligned D ha) (switch D ha) s
  apply SFT.Hom.ext'
  rfl

private lemma detect_finite {M : Type} [TopologicalSpace M] [T2Space M] [Plots M] [CManifold M]
    {U : Set M} (fin : Uᶜ.Finite) (dim : ∀ x : M, 0 < cdim x) :
    Injective (pullH ℚ (subVal U) 1) := by
  refine Vanishing.Removable.injective ?_ (isClosed_compl_iff.mp fin.isClosed)
  intro x _ V hv
  obtain ⟨W,hx,o,sub,⟨e⟩⟩ := (hasDim_cdim x).disk hv
  have := e.contractibleSpace
  refine ⟨W,o.mem_nhds hx,sub,inferInstanceAs (SimplyConnectedSpace W),?_⟩
  rw [← Subtype.image_preimage_val]
  apply IsPathConnected.image _ continuous_subtype_val
  rw [← e.symm.isPathConnected_preimage,← compl_compl U,preimage_compl,preimage_compl]
  refine Set.Countable.isPathConnected_compl_of_one_lt_rank ?_
    ((fin.countable.preimage Subtype.val_injective).preimage e.symm.injective)
  apply Module.one_lt_rank_of_one_lt_finrank
  rw [← Module.finrank_mul_finrank ℝ ℂ]
  have := dim x
  simp [Cn]
  omega

lemma graph_of_vanishing [T2Space (X.pt s)] [CManifold (X.pt s)]
    (dim : ∀ x : X.pt s, 0 < cdim x)
    {P : Set ((total D ha).pt s)} (fin : P.Finite)
    (x : (pair (glue D ha)).HB s ℚ 1)
    (kill : pullH ℚ (subVal Pᶜ) 1 (into D ha s x) = 0) :
    forgetB s ℚ 1 (glue D ha) x = 0 := by
  let f := (right D ha).an s
  have inj : Injective f := by
    suffices LeftInverse ((proj D ha).an s) f from this.injective
    intro x
    apply Subtype.ext
    change D.p.pt ((top D ha).pt x.val) = x.val
    rw [← Scheme.pt.pt_comp,top_p]
    rfl
  let U := f ⁻¹' Pᶜ
  let g : C(U,↥(Pᶜ)) := ⟨fun y => ⟨f y,y.prop⟩,(f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have cf : Uᶜ.Finite := by
    rw [show U = f ⁻¹' Pᶜ from rfl,preimage_compl,compl_compl]
    exact fin.preimage inj.injOn
  apply (singleB s ℚ 1 X).injective
  apply detect_finite cf dim
  rw [map_zero,map_zero,← right_into,← pullH_comp_apply]
  rw [show f.comp (subVal U) = (subVal Pᶜ).comp g from rfl,pullH_comp_apply,kill,map_zero]

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.right_into
#print axioms JSP1045.Prym.Central.graph_of_vanishing
