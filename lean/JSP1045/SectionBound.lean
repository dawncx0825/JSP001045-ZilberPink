import JSP1045.PieceMatrix
import JSP1045.SemiDense

/-! Growth along one section on each member of a finite cover controls
all lifts, since their changes of Betti marking are rational. -/
noncomputable section
namespace JSP1045.PanelGrowth

open Set _root_.Topology Filter Matrix
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi.GrowthData Coefficients PurePeriod

variable {H : Hall} {V : Set H.Pt} {n : Type} [DecidableEq n] [Fintype n]
    {X : Panel 2 H n}

theorem PieceBound.cover {F : H.Mark → ℝ} {A : Type} [Finite A] {U : A → Set H.Pt}
    (su : ∀ a, SA univ (· ∈ U a))
    (cov : ∀ t ∈ V, ∃ a, t ∈ U a) (h : ∀ a, PieceBound H (U a) F) :
    PieceBound H V F := by
  classical
  let _ := Fintype.ofFinite A
  choose g sg ng hg using h
  let f (a) (t : H.Pt) := if e : t ∈ U a then g a ⟨t,e⟩ else 0
  have sf (a) : SA univ (f a) := (su a).dite (sg a) (by sadef)
  have nf (a t) : 0 ≤ f a t := by
    unfold f
    split
    · exact ng _ _
    exact le_rfl
  refine ⟨fun t => ∑ a, f a t.val,SA.sum (fun i _ => (sf i).comp SA.self.val),
    fun t => Finset.sum_nonneg fun a _ => nf _ _,?_⟩
  intro S _ _ _ x cx sx hx
  let T (a) := (H.loc ∘ x) ⁻¹' U a
  have st (a) : SASpace univ (T a) := SASpace.subtype ((su a).comp sx)
  choose C hc ec using fun a => hg a (fun z : T a => x z.val) (cx.comp continuous_subtype_val)
    (sx.comp SA.self.val) (fun z => z.prop)
  refine ⟨∑ a, C a,Finset.sum_nonneg fun a _ => hc a,fun t => ?_⟩
  obtain ⟨a,ha⟩ := cov _ (hx t)
  refine (ec a ⟨t,ha⟩).trans (mul_le_mul (Finset.single_le_sum (f := C) (fun i _ => hc i)
    (Finset.mem_univ a)) ?_ (ng a _) (Finset.sum_nonneg fun i _ => hc i))
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => f i (H.loc (x t)))
    (fun i _ => nf _ _) (Finset.mem_univ a))
  unfold f
  rw [dite_eq_left ha]

theorem piece_section (hv : X.Sound) (x : V → H.Mark) (cx : Continuous x)
    (e : ∀ t, H.loc (x t) = t.val)
    (h : ∀ i j, Maj (fun t => (X.P (x t)).val i j)) :
    PieceBound H V (frameSize X.P) := by
  let r (t : V) := (X.P (x t)).val
  let w (z : H.loc ⁻¹' V) := x ⟨H.loc z.val,z.prop⟩
  have cw : Continuous w := cx.comp ((H.loc.continuous.comp continuous_subtype_val).subtype_mk _)
  let L (z : H.loc ⁻¹' V) := (X.P z.val * (X.P (w z))⁻¹).val
  refine piece_matrix (H := H) (P := X.P) r h L ?_ (fun z => ?_)
  · intro q
    have c : Continuous L := (Units.continuous_val.comp
      ((hv.cont.comp continuous_subtype_val).mul (hv.cont.comp cw).inv))
    ext i j
    let a := fun t => L (q t) i j
    have ca : Continuous a :=
      (continuous_apply j).comp ((continuous_apply i).comp (c.comp q.continuous))
    have sub : range a ⊆ range (algebraMap ℚ ℂ) := by
      rintro _ ⟨t,rfl⟩
      let z := q t
      have d : H.loc (w z) = H.loc z.val := e _
      refine ⟨(X.shift (w z) z.val d).val i j, ?_⟩
      change _ = (X.P z.val * (X.P (w z))⁻¹).val i j
      rw [X.P_eq _ _ d,mul_inv_cancel_right]
      rfl
    exact (countable_range _).isTotallyDisconnected _ sub (isPreconnected_range ca)
      (mem_range_self 0) (mem_range_self 1)
  · change _ = ((X.P z.val * (X.P (w z))⁻¹) * X.P (w z)).val
    rw [inv_mul_cancel_right]

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.piece_section
