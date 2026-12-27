import JSP1045.PrymNearVertical
import JSP1045.PrymNearStar

/-! Move the radius while keeping the central time section fixed.
The transport on the interior family is detected by a single class
on the pullback of the cut over the radius interval. -/
noncomputable section
set_option maxHeartbeats 650000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter Topology
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Central Near
open scoped unitInterval

section
variable {T S : Scheme.{0}} {Y : SFT T} {X : SFT S} {e : T ⟶ S}
    (c : SFT.Cart e Y X)
    {B : Type} [TopologicalSpace B] {u v : B}
    (f : C(B,T.pt ℂ)) (γ : Path u v)
    {A : Type} [TopologicalSpace A] {m : C(A,ℂ)} (q : C(I,ℂ)) {x y : ℂ}

private lemma rung_eval (loc : C(A,X.X.pt ℂ))
    (j : C(ladder m q,traceSpace Y f γ))
    (hj : ∀ t, (j t).val.2 = t.val.2 ∧ c.hom.pt (j t).val.1 = loc t.val.1)
    (i : I) (eq : q i = x) {w} (hw : γ i = w) (g : C(fiber m x,Y.pt (f w)))
    (hg : ∀ b, c.hom.pt (g b).val = loc b.val) :
    j.comp (rung m q i eq) = (enter Y f γ i hw).comp g := by
  apply ContinuousMap.ext
  intro b
  let k := rung m q i eq b
  exact trace_unique c f γ ((hj k).2.trans (hg b).symm) (hj k).1

private lemma rung_probe (st : (single Y).Stiff (SFT.anOver T) f)
    (a : q 0 = x) (b : q 1 = y)
    (loc : C(A,X.X.pt ℂ))
    (h : ∀ t : ladder m q, X.π.pt (loc t.val.1) = e.pt (f (γ t.val.2)))
    (g : C(fiber m x,Y.pt (f u))) (k : C(fiber m y,Y.pt (f v)))
    (gl : ∀ z, c.hom.pt (g z).val = loc z.val) (kr : ∀ z, c.hom.pt (k z).val = loc z.val)
    (w : (single Y).HB (f u) ℚ 1) :
    ∃ d : cohom ℚ (ladder m q) 1,
      pullH ℚ (rung m q 0 a) 1 d = pullH ℚ g 1 (singleB (f u) ℚ 1 Y w) ∧
      pullH ℚ (rung m q 1 b) 1 d =
        pullH ℚ k 1 (singleB (f v) ℚ 1 Y (st.tr ℚ 1 (.mk γ) w)) := by
  let r : C(ladder m q,I) := ⟨fun t => t.val.2,continuous_subtype_val.snd⟩
  let l : C(ladder m q,X.X.pt ℂ) :=
    ⟨fun t => loc t.val.1,loc.continuous.comp continuous_subtype_val.fst⟩
  obtain ⟨j,hj⟩ := trace_exists c f γ r l h
  have le := rung_eval c f γ q loc j hj 0 a γ.source g gl
  have re := rung_eval c f γ q loc j hj 1 b γ.target k kr
  obtain ⟨d,dl,dr⟩ := probe_single st γ w
  have lh : pullH ℚ (enter Y f γ 0 γ.source) 1 d = singleB (f u) ℚ 1 Y w := dl
  have rh : pullH ℚ (enter Y f γ 1 γ.target) 1 d =
      singleB (f v) ℚ 1 Y (st.tr ℚ 1 (.mk γ) w) := dr
  refine ⟨pullH ℚ j 1 d,?_,?_⟩
  · rw [← lh,← pullH_comp_apply,← pullH_comp_apply,le]
  · rw [← rh,← pullH_comp_apply,← pullH_comp_apply,re]
end

variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C) {P : InteriorCover W u C}
    (c : SFT.Cart (Sp.map C.star.loc.ψ) P.curve F.curve)
    {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ} {y : C.forget.An b} (a : SectionAt (W := W) y)
    {x z : C.star.U.Pt} {D N : Set (F.disk a)}
    (A : Corners (F.proj a) (F.exchange a) D N)
    {ε δ : ℝ} {V U : Set ℂ} [StiffGeometry]

theorem vertical_read (L : A.Comparison V ε) (R : A.Comparison V δ)
    (hp : IsProperMap A.clock) (move : ∀ x, A.clock x ∈ U → CanMove A.clock ∅ x)
    (q : C(I,ℂ)) (mem : ∀ i, q i ∈ U) (v : ∀ i, q i ∈ V)
    (e : q 0 = ε) (f : q 1 = δ) (γ : Path x z)
    (hover : ∀ i, (Sp.map C.star.loc.ψ).pt (C.star.U.H.seat (γ i)) = (a.j (q i)).val)
    (l : (Sp.map C.star.loc.ψ).pt (C.star.U.H.seat x) = (a.j ε).val)
    (r : (Sp.map C.star.loc.ψ).pt (C.star.U.H.seat z) = (a.j δ).val)
    (w : P.betti x) (k : partH (F.proj a) D) :
    L.Rel (F.readStar (P := P) c a (x := x) (t := ε) l w) k ↔
      R.Rel (F.readStar (P := P) c a (x := z) (t := δ) r (carry P γ w)) k := by
  have := F.separated
  let loc := (F.above a).comp (subVal A.A)
  have h (t : ladder A.clock q) : F.curve.π.pt (loc t.val.1) =
      (Sp.map C.star.loc.ψ).pt (C.star.U.H.seat (γ t.val.2)) :=
    (F.above_eq a t.val.1.val).trans ((congrArg (fun j => (a.j j).val)
      (show A.clock t.val.1 = q t.val.2 from t.prop)).trans (hover _).symm)
  let α := onLevel (p := A.clock) (q := F.proj a) (U := {(ε:ℂ)}) (subVal A.A) (fun _ => rfl)
  let β := onLevel (p := A.clock) (q := F.proj a) (U := {(δ:ℂ)}) (subVal A.A) (fun _ => rfl)
  let g := fromView (F.starView (P := P) c a (x := x) (t := ε) l)
  let k' := fromView (F.starView (P := P) c a (x := z) (t := δ) r)
  obtain ⟨d,h₀,h₁⟩ := rung_probe (m := A.clock) (Y := P.curve) (X := F.curve)
    c C.star.U.H.seat γ q P.stiff e f loc h (g.comp α) (k'.comp β)
    (fun t => F.star_loc (P := P) c a (x := x) (t := ε) l (α t))
    (fun t => F.star_loc (P := P) c a (x := z) (t := δ) r (β t)) w
  let s₀ := singleB (C.star.U.H.seat x) ℚ 1 P.curve w
  let s₁ := singleB (C.star.U.H.seat z) ℚ 1 P.curve (carry P γ w)
  have eq₀ : pullH ℚ (g.comp α) 1 s₀ =
      A.cut ε (F.readStar (P := P) c a (x := x) (t := ε) l w) :=
    pullH_comp_apply ℚ g α s₀
  have eq₁ : pullH ℚ (k'.comp β) 1 s₁ =
      A.cut δ (F.readStar (P := P) c a (x := z) (t := δ) r (carry P γ w)) :=
    pullH_comp_apply ℚ k' β s₁
  have eq := L.cutSpec.vertical R.cutSpec hp move mem v e f (A.centralCut k) d
  exact (Iff.trans (iff_of_eq (congrArg (L.embed k = ·) (h₀.trans eq₀).symm)) eq).trans
    (iff_of_eq (congrArg (R.embed k = ·) (h₁.trans eq₁)))

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.vertical_read
