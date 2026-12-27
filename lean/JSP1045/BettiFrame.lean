import JSP1045.MarkLift
import JSP1045.MarkInvariant
import OAI.NumberTheory.Transcendence.MixedTate.AV.ExtExp

/-! The semiabelian period frame over the complex numbers. A single
rational basis of exponential periods works for all marked points and
all subgroups. -/

noncomputable section
namespace JSP1045.BettiFrame

open AlgebraicGeometry Set Module Matrix
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open HomologyPeriods

attribute [local instance] expTheory

abbrev q := Sp.pt (.id ℂ)

abbrev Index (G : AGp (Sp ℂ)) := Fin (finrank ℚ (G.latticeQ q))

variable {G : AGp (Sp ℂ)}

def basis (G : AGp (Sp ℂ)) : Basis (Index G) ℚ (G.latticeQ q) :=
  finBasis ℚ (G.latticeQ q)

def coord (v : G.latticeQ q) : Index G → ℂ := fun i => ((basis G).repr v i : ℂ)

def period (G : AGp (Sp ℂ)) : (Index G → ℂ) →ₗ[ℂ] LieG G :=
  (Pi.basisFun ℂ (Index G)).constr ℂ (fun i => ((basis G) i).val)

theorem coord_rat (v : G.latticeQ q) : IsRationalPoint ℚ (coord v) := by
  intro σ _
  funext i
  exact map_ratCast σ _

theorem period_coord (v : G.latticeQ q) : period G (coord v) = v.val := by
  conv_lhs =>
    rw [← (Pi.basisFun ℂ (Index G)).sum_repr (coord v), map_sum]
    simp only [map_smul, period, Basis.constr_basis, Pi.basisFun_repr]
  have h := congrArg (G.latticeQ q).subtype ((basis G).sum_repr v)
  simpa only [map_smul,
    coord, Rat.cast_smul_eq_qsmul, map_sum, Submodule.subtype_apply] using h

/-- Coordinates of integral periods in a Lie subspace. -/
def betti (L : Submodule ℂ (LieG G)) : Submodule ℂ (Index G → ℂ) :=
  Submodule.span ℂ ((fun v : G.lattice q => coord (G.incQ q v)) '' {v | v.val ∈ L})

theorem mem_betti {L : Submodule ℂ (LieG G)} {v : G.lattice q} (hv : v.val ∈ L) :
    coord (G.incQ q v) ∈ betti L :=
  Submodule.subset_span ⟨v,hv,rfl⟩

theorem betti_rat (L : Submodule ℂ (LieG G)) :
    DefinedOver ℚ (SetLike.coe (betti L)) := by
  apply DefinedOver.sub_span
  rintro σ hs _ ⟨v,hv,rfl⟩
  rw [coord_rat _ σ hs]
  exact ⟨v,hv,rfl⟩

theorem betti_image (L : Submodule ℂ (LieG G)) : (betti L).map (period G) ≤ L := by
  rw [Submodule.map_le_iff_le_comap, betti, Submodule.span_le]
  rintro _ ⟨v,hv,rfl⟩
  change period G (coord (G.incQ q v)) ∈ L
  rw [period_coord]
  exact hv

variable (d : G.SemiData)

theorem tor_image : (betti (d.p.d q).ker).map (period G) = (d.p.d q).ker := by
  refine le_antisymm (betti_image _) ?_
  conv_lhs =>
    rw [(d.seq.exact_d q).linearMap_ker_eq, ← Submodule.map_top, ← (d.torus.balanced q).span]
  rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
  intro v hv
  let x := d.i.dZ q ⟨v,hv⟩
  have hx : x.val ∈ (d.p.d q).ker := LinearMap.mem_ker.mpr (d.seq.zero_d v)
  exact ⟨_,mem_betti (v := x) hx,period_coord _⟩

/-- Real linear combinations of integral periods have real coordinates. -/
theorem lift_real (L : Submodule ℂ (LieG G)) {a : LieG d.A}
    (ha : a ∈ Submodule.span ℝ ((d.p.d q) '' {v | v ∈ L ∧ v ∈ G.lattice q})) :
    ∃ x ∈ betti L, star x = x ∧ d.p.d q (period G x) = a := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨v,⟨hL,hv⟩,rfl⟩ := ha
    let x : G.lattice q := ⟨v,hv⟩
    refine ⟨_, mem_betti (v := x) hL, coord_rat _ Complex.conjAe.toRingEquiv (.rat _), ?_⟩
    rw [period_coord]
    rfl
  | zero => exact ⟨0, zero_mem _, star_zero _, by rw [map_zero,map_zero]⟩
  | add _ _ _ _ h h' =>
    obtain ⟨x,hx,sx,rfl⟩ := h
    obtain ⟨y,hy,sy,rfl⟩ := h'
    exact ⟨_, add_mem hx hy, by rw [star_add, sx, sy], by rw [map_add,map_add]⟩
  | smul r _ _ h =>
    obtain ⟨x,hx,sx,rfl⟩ := h
    exact ⟨_, (betti L).smul_mem (r : ℂ) hx, by simp [star_smul,sx],
      by rw [map_smul,map_smul,Complex.coe_smul]⟩

theorem real_period (a : LieG d.A) :
    ∃ x, star x = x ∧ d.p.d q (period G x) = a := by
  have h : (d.A.lattice q : Set (LieG d.A)) ⊆
      (d.p.d q) '' {v | v ∈ (⊤ : Submodule ℂ (LieG G)) ∧ v ∈ G.lattice q} := by
    intro v hv
    obtain ⟨x,hx⟩ := d.surj_dZ q ⟨v,hv⟩
    exact ⟨_,⟨trivial,x.property⟩,congrArg Subtype.val hx⟩
  have ha : a ∈ Submodule.span ℝ (d.A.lattice q : Set (LieG d.A)) := by
    rw [d.av.span_lattice q]
    trivial
  obtain ⟨x,_,hx⟩ := lift_real d ⊤ (Submodule.span_mono h ha)
  exact ⟨x,hx⟩

/-- The actual period frame at the identity complex place. -/
def data : SemiPeriods (Index G) (LieG G) (LieG d.A) where
  period := period G
  proj := d.p.d q
  tor := betti (d.p.d q).ker
  rat := betti_rat _
  tor_image := tor_image d
  real_period := real_period d
  dim := by
    unfold Index
    rw [Fintype.card_fin,AGp.finrank_latticeQ,d.finrank_lattice]

theorem rationalPeriods : (data d).homology.RationalPeriods d := by
  intro a ha
  have h : a ∈ G.lattice q := ha
  let v : G.latticeQ q := ⟨a,AGp.lattice_le_latticeQ h⟩
  exact ⟨coord v, coord_rat v, period_coord v⟩

variable (L : Submodule ℂ (LieG G))
    (htor : Submodule.span ℂ {v | v ∈ L ⊓ (d.p.d q).ker ∧ v ∈ G.lattice q} =
      L ⊓ (d.p.d q).ker)
    (hab : Submodule.span ℝ ((d.p.d q) '' {v | v ∈ L ∧ v ∈ G.lattice q}) =
      (L.map (d.p.d q)).restrictScalars ℝ)
include htor hab

theorem subPeriods : (data d).SubPeriods (betti L) L where
  rat := betti_rat _
  image := betti_image _
  tor_image := by
    change L ⊓ (d.p.d q).ker ≤ (betti L ⊓ betti (d.p.d q).ker).map (period G)
    rw [← htor, Submodule.span_le]
    rintro v ⟨⟨hL,hk⟩,hv⟩
    let x : G.lattice q := ⟨v,hv⟩
    exact ⟨_,⟨mem_betti (v := x) hL,mem_betti (v := x) hk⟩,period_coord _⟩
  real_period a ha := lift_real d L (by rw [hab]; exact ha)

theorem mark_lift {u : LieG G} (hu : ∃ v ∈ L, u - v ∈ G.latticeQ q) :
    ∃ (e : Option (Index G) → ℂ) (K : Submodule ℂ (Option (Index G) → ℂ)),
      e ∈ ((data d).homology.markedMHS u).F 0 ∧ pr e = 1 ∧
      K ≤ L.comap (markedTheta (data d).homology.projPeriod pr u) ∧
      DefinedOver ℚ {v | v - e ∈ K} ∧
      ∀ t v, v - e ∈ K → (((data d).homology.markedMHS u).action t).val *ᵥ v - e ∈ K := by
  obtain ⟨v,hv,hq⟩ := hu
  let a : G.latticeQ q := ⟨u-v,hq⟩
  apply (subPeriods d L htor hab).mark_lift (coord_rat a)
  change u - period G (coord a) ∈ L
  rw [period_coord, show a.val = u - v from rfl, sub_sub_cancel]
  exact hv

end JSP1045.BettiFrame

#print axioms JSP1045.BettiFrame.data
#print axioms JSP1045.BettiFrame.rationalPeriods
#print axioms JSP1045.BettiFrame.mark_lift
