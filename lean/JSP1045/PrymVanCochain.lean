import JSP1045.PrymVanRemoval
import OAI.NumberTheory.Transcendence.Geo.Betti.Subdivision

/-! Descent in degree one from local primitives. Singular cochains
constructed from small paths are corrected by barycentric subdivision. -/
noncomputable section
namespace JSP1045.Prym.Vanishing
open OAI.NumberTheory.Transcendence Betti
open Set Function Filter Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def ZeroOn (U : Set X) (c : (cochain ℚ X).E 1) : Prop :=
  ∀ ⦃a b : X⦄ (p : Path a b), range p ⊆ U → pathEval p c = 0

lemma zeroOn_iff (U : Set X) (c : (cochain ℚ X).E 1) :
    ZeroOn U c ↔ (Test.res (X := Test.all X) U).f 1 c = 0 := by
  rw [Test.res_zero_iff (X := Test.all X) (A := ℚ) (U := U) 1 (show ((1:ℕ):ℤ) = 1 from rfl) c]
  constructor
  · intro h s hs
    change eval 1 (by rfl) c (show C(simplex 1,X) from s) = 0
    rw [← edge_toPath s]
    exact h _ (range_subset_iff.mpr fun t => hs (interval.symm t))
  · intro h a b p hp
    exact h (edge p) (fun t => hp (mem_range_self (interval t)))

def Potential (q : C(Y,X)) (c : (cochain ℚ Y).E 1) (U : Set X) (g : X → ℚ) : Prop :=
  ∀ ⦃a b : Y⦄ (p : Path a b), range p ⊆ q ⁻¹' U →
    pathEval p c = g (q b) - g (q a)

lemma small_patch {U : Set X} {g : X → ℚ} {d : (cochain ℚ X).E 1}
    (hd : Potential (.id X) d U g) :
    (Test.res (X := Test.all X) U).f 2 ((cochain ℚ X).d rfl d) = 0 := by
  let b := (evalZero (A := ℚ)).symm g
  have h : ZeroOn U (d - (cochain ℚ X).d (show (0:ℤ)+1 = 1 from rfl) b) := by
    intro a z p hp
    rw [map_sub,pathEval_d,sub_eq_zero]
    rw [show evalZero b = g from AddEquiv.apply_symm_apply _ _];exact hd p hp
  have e := (zeroOn_iff ..).mp h
  rw [map_sub,sub_eq_zero] at e
  change (Test.res (X := Test.all X) U).f 2 (((Test.all X).cochain ℚ).d rfl d) = _
  rw [← Cx.Hom.comm,e,Cx.Hom.comm]
  simp

theorem realize_small (q : C(Y,X)) {c : (cochain ℚ Y).E 1} (hc : (cochain ℚ Y).Cycle c)
    (d : (cochain ℚ X).E 1)
    (loc : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ g, Potential q c U g ∧ Potential (.id X) d U g) :
    ∃ a, pullH ℚ q 1 a = (cochain ℚ Y).cl c := by
  let δ := (cochain ℚ X).d (show (1:ℤ)+1 = 2 from rfl) d
  have hδ : Test.LocallyZero (X := Test.all X) δ := by
    intro x
    obtain ⟨U,o,hx,g,-,hd⟩ := loc x
    exact ⟨U,o,hx,small_patch hd⟩
  obtain ⟨b,hb,hz⟩ := (Test.subdivides_all (Z := X)).exact
    (show (1:ℤ)+1 = 2 from rfl) δ hδ (Cx.cycle_d ..)
  have ck : (cochain ℚ X).Cycle (d-b) := by
    rw [Cx.cycle_iff (show (1:ℤ)+1 = 2 from rfl),map_sub]
    exact sub_eq_zero.mpr hb.symm
  let r := (pull ℚ q).f 1 (d-b) - c
  have cr : (cochain ℚ Y).Cycle r := (ck.map _).sub hc
  have hr : Test.LocallyZero (X := Test.all Y) r := by
    intro y
    obtain ⟨U,o,hy,g,hc',hd⟩ := loc (q y)
    refine ⟨q ⁻¹' U,o.preimage q.continuous,hy,(zeroOn_iff ..).mp ?_⟩
    have h := (zeroOn_iff U _).mpr (hz U (small_patch hd))
    intro a z p hp
    have sub : range (p.map q.continuous) ⊆ U :=
      range_subset_iff.mpr fun t => hp (mem_range_self t)
    unfold r
    rw [map_sub,pathEval_pull,map_sub,h _ sub,sub_zero,hd _ sub,hc' p hp]
    exact sub_self _
  obtain ⟨u,hu,-⟩ := (Test.subdivides_all (Z := Y)).acyclic
    (show (0:ℤ)+1 = 1 from rfl) r hr cr
  refine ⟨(cochain ℚ X).cl (d-b),?_⟩
  rw [pullH_apply,Cx.Hom.H_cl _ ck,← sub_eq_zero,← Cx.cl_sub (ck.map _) hc,Cx.cl_eq_zero cr]
  exact (Cx.bdry_iff rfl _).mpr ⟨u,hu⟩

open scoped unitInterval

variable [LocallyPathConnectedSpace Y]
    (q : C(Y,X)) (hq : IsOpenMap q) (sur : Surjective q)
    {c : (cochain ℚ Y).E 1}

include hq sur

lemma patch_agree {U V : Set X} {g f : X → ℚ}
    (ou : IsOpen U) (ov : IsOpen V) (hu : Potential q c U g) (hv : Potential q c V f)
    {a b : X} (p : Path a b) (up : range p ⊆ U) (vp : range p ⊆ V) :
    g b - g a = f b - f a := by
  have lc : IsLocallyConstant (fun t => g (p t) - f (p t)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun t => ?_
    obtain ⟨y,hy⟩ := sur (p t)
    let A := q ⁻¹' (U ∩ V)
    have yo : IsOpen A := (ou.inter ov).preimage q.continuous
    have ym : y ∈ A := show q y ∈ U ∩ V by
      rw [hy];exact ⟨up (mem_range_self t),vp (mem_range_self t)⟩
    have m : p t ∈ q '' pathComponentIn A y := ⟨y,mem_pathComponentIn_self ym,hy⟩
    filter_upwards [p.continuous.continuousAt
      ((hq _ (yo.pathComponentIn y)).mem_nhds m)] with z hz
    obtain ⟨w,⟨l,hl⟩,hw⟩ := hz
    have e := (hu l (range_subset_iff.mpr fun t => (hl t).1)).symm.trans
      (hv l (range_subset_iff.mpr fun t => (hl t).2))
    rw [hy,hw] at e
    linarith
  have e := lc.apply_eq_of_preconnectedSpace (1:I) 0
  rw [p.target,p.source] at e
  linarith

theorem potential_descend (hc : (cochain ℚ Y).Cycle c)
    (loc : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ g, Potential q c U g) :
    ∃ a, pullH ℚ q 1 a = (cochain ℚ Y).cl c := by
  classical
  choose U o m g h using loc
  let v : ∀ ⦃a b : X⦄, Path a b → ℚ :=
    fun ⦃a b⦄ p => if j : ∃ x, range p ⊆ U x then g j.choose b - g j.choose a else 0
  refine realize_small q hc (ofPath v) fun x => ⟨U x,o x,m x,g x,h x,?_⟩
  intro a b p hp
  have e : ∃ z, range p ⊆ U z := ⟨x,hp⟩
  rw [pathEval_ofPath]
  unfold v
  rw [dite_eq_left e]
  exact patch_agree q hq sur (o _) (o x) (h _) (h x) p e.choose_spec hp

end JSP1045.Prym.Vanishing
#print axioms JSP1045.Prym.Vanishing.potential_descend
