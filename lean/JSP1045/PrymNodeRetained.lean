import JSP1045.PrymNodeCommon
import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine

/-! The coefficient of the leading term vanishes at every branch
point retained on the open curve. The deleted poles are excluded. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence LogFam LogSch
open Scheme.IdealSheafData
variable {K : Type} [Field K] {P : SNC K} {x : P.bar.X}
    {s v a w : P.bar.X.Raw} {m : (omega P.bar).Raw} {l : (logOmega P).Raw}

lemma coord_unique {S : Scheme.{0}} {X : SFT S} {z : X.X} {t : X.X.Os z}
    (c : X.π.Chart z (fun _ : Unit => t)) {u r : X.X.Os z}
    (h : u • ((od X).stalk z).dx t = r • ((od X).stalk z).dx t) : u = r := by
  let A := (LogFam.ofSFT S).obj X
  let b := A.strictBasis (unitsMap_strict X.π z) c
  have d : u • b () = r • b () := by
    rw [show b () = ((od X).stalk z).dx t from A.strictBasis_apply _ _ _]
    exact h
  have e := congrArg (b.coord ()) d
  simpa using e

variable [DivisorFacts]

omit [DivisorFacts] in
lemma retained_order (hx : x ∈ Set.range P.j.hom) (i : P.Label) :
    (1 : P.bar.X.Os x) ∈ (P.D i).stalk x := by
  have h := (P.range x).mp hx i
  rw [mem_support_iff_stalk_ne_top,not_not] at h
  rw [h]
  exact Submodule.mem_top

lemma InBasis.retained (hx : x ∈ Set.range P.j.hom)
    (chart : P.bar.π.Chart x (fun _ : Unit => s x))
    (hm : InBasis P.bar v s m a x)
    (eq : poleMap P x (m x) = w x • l x) :
    ∃ r : P.bar.X.Os x, a x = v x * w x * r ∧
      l x = r • (P.family.diff.stalk x).dx (s x) := by
  obtain ⟨inj,lift⟩ := pole_clear P x 1 (retained_order hx)
  obtain ⟨u,hu⟩ := lift (l x)
  rw [one_smul] at hu
  obtain ⟨r,hr⟩ := rank_one ((LogFam.ofSFT (Sp K)).obj P.bar)
    (unitsMap_strict P.bar.π x) chart u
  have scalar (t : P.bar.X.Os x) (z : omega P.bar x) :
      poleMap P x (t • z) = t • poleMap P x z := by
    erw [map_smulₛₗ]
    exact congrArg (· • poleMap P x z) (DFunLike.congr_fun (Hom.id_mapOs x) t)
  have d : m x = w x • (show omega P.bar x from u) := inj (eq.trans (by rw [scalar,hu]))
  refine ⟨r,coord_unique (X := P.bar) chart ?_,?_⟩
  · unfold InBasis at hm
    rw [← hm,d,← hr,mul_smul,mul_smul]
  · rw [← hu,← hr,scalar,pole_dx]

theorem retained_vanish {z : P.bar.X.pt ℂ} (hx : z.support ∈ Set.range P.j.hom)
    (chart : P.bar.π.Chart z.support (fun _ : Unit => s z.support))
    (hm : InBasis P.bar v s m a z.support)
    (eq : poleMap P z.support (m z.support) = w z.support • l z.support)
    (zero : ¬ IsUnit (w z.support)) : z.eval a = 0 := by
  obtain ⟨r,hr,_⟩ := hm.retained hx chart eq
  rw [pt.eval_eq_zero_iff,hr]
  exact fun h => zero (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h))

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.retained_vanish
