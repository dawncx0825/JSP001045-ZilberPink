import JSP1045.PrymNearCarriage
import JSP1045.PrymNearEndAxis

/-! Compare smooth Betti classes on the full star with those of the
fixed-time probes at the endpoints. -/
noncomputable section
set_option maxHeartbeats 500000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Function Set
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Central Near
open scoped unitInterval

variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C) {P : InteriorCover W u C}
    (c : SFT.Cart (Sp.map C.star.loc.ψ) P.curve F.curve)
    {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ} {y : C.forget.An b} (a : SectionAt (W := W) y)
    {x : C.star.U.Pt} {t : ℂ}
    (e : (Sp.map C.star.loc.ψ).pt (C.star.U.H.seat x) = (a.j t).val)

def starView : P.curve.pt (C.star.U.H.seat x) ≃ₜ fiber (F.proj a) t :=
  (c.ptHomeo e).trans (F.axisFiber a t)

def readStar : P.betti x →ₗ[ℚ] H (F.proj a) t :=
  (pullH ℚ (fromView (F.starView c a e)) 1).comp
    (singleB (C.star.U.H.seat x) ℚ 1 P.curve).toLinearMap

lemma star_loc (z : fiber (F.proj a) t) :
    c.hom.pt ((fromView (F.starView c a e) z).val) = F.above a z.val := by
  obtain ⟨w,rfl⟩ := (F.starView c a e).surjective z
  change c.hom.pt (((F.starView c a e).symm (F.starView c a e w)).val) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

variable {R : Ribbon C.forget.pt (Near.time C)} (V : Windows F.curve.π.pt F.flip.hom.pt R)
    {x₀ x₁ : C.star.U.Pt}

def AtTime (R : Ribbon C.forget.pt (Near.time C)) (t : ℂ) (i : I) (v : C.star.U.Pt) :=
  (Sp.map C.star.loc.ψ).pt (C.star.U.H.seat v) = R.j (i,t)

lemma at_time {γ : Path x₀ x₁} (h : ∀ i, AtTime R t i (γ i))
    {i : I} {w} (e : γ i = w) : AtTime R t i w := e ▸ h i

abbrev starAt {i : I} (h : AtTime R t i x) : P.betti x →ₗ[ℚ] H (F.proj (slice R i)) t :=
  F.readStar (P := P) c (slice R i) (t := t) (x := x) h

def carry [StiffGeometry] (P : InteriorCover W u C) (γ : Path x₀ x₁) :
    P.betti x₀ → P.betti x₁ := fun v => P.stiff.tr ℚ 1 (.mk γ) v

theorem smooth_across [StiffGeometry] (γ : Path x₀ x₁)
    (h : ∀ i, AtTime R t i (γ i))
    (h₀ : AtTime R t 0 x₀) (h₁ : AtTime R t 1 x₁)
    {D N : Set (F.disk (slice R 0))} {D' N' : Set (F.disk (slice R 1))}
    (A : Corners (F.proj (slice R 0)) (F.exchange (slice R 0)) D N)
    (B : Corners (F.proj (slice R 1)) (F.exchange (slice R 1)) D' N')
    {l : C(A.A,V.Z)} {r : C(B.A,V.Z)}
    (ml : ∀ z, V.r (l z) = A.clock z) (mr : ∀ z, V.r (r z) = B.clock z)
    (bl : ∀ z, V.b (l z) = 0) (br : ∀ z, V.b (r z) = 1)
    (gl : ∀ z, V.loc (l z) = F.above (slice R 0) z.val)
    (kr : ∀ z, V.loc (r z) = F.above (slice R 1) z.val)
    (w : P.betti x₀) :
    Across ml mr
      (A.cut t (F.starAt (P := P) c (R := R) (i := 0) (x := x₀) (t := t) h₀ w))
      (B.cut t (F.starAt (P := P) c (R := R) (i := 1) (x := x₁) (t := t) h₁
        (carry P γ w))) := by
  let g := fromView (F.starView (P := P) c (slice R 0) (x := x₀) (t := t) h₀)
  let k := fromView (F.starView (P := P) c (slice R 1) (x := x₁) (t := t) h₁)
  have eq (z : fiber V.r t) :
      F.curve.π.pt (V.loc z.val) = (Sp.map C.star.loc.ψ).pt (C.star.U.H.seat (γ (V.b z.val))) :=
    (Ribbon.section_eq _ _ _ z.val).trans ((congrArg (fun w => R.j (V.b z.val,w))
      (show V.r z.val = t from z.prop)).trans (h _).symm)
  let α := onLevel (p := A.clock) (q := F.proj (slice R 0)) (U := {t}) (subVal A.A) (fun _ => rfl)
  let β := onLevel (p := B.clock) (q := F.proj (slice R 1)) (U := {t}) (subVal B.A) (fun _ => rfl)
  have lq (z) : c.hom.pt ((g.comp α z).val) = V.loc (l z.val) :=
    (F.star_loc (P := P) c (slice R 0) (x := x₀) (t := t) h₀ (α z)).trans (gl _).symm
  have rq (z) : c.hom.pt ((k.comp β z).val) = V.loc (r z.val) :=
    (F.star_loc (P := P) c (slice R 1) (x := x₁) (t := t) h₁ (β z)).trans (kr _).symm
  have v := cart_across (Y := P.curve) (X := F.curve) (m := A.clock) (n := B.clock) (l := l) (r := r) (ε := t) (t := V.r) c C.star.U.H.seat γ P.stiff V.b V.loc eq ml mr bl br (g.comp α) (k.comp β) lq rq w
  let y := singleB (C.star.U.H.seat x₀) ℚ 1 P.curve w
  let z := singleB (C.star.U.H.seat x₁) ℚ 1 P.curve (carry P γ w)
  have a : pullH ℚ (g.comp α) 1 y = A.cut t (F.starAt c h₀ w) :=
    pullH_comp_apply ℚ g α y
  have b : pullH ℚ (k.comp β) 1 z = B.cut t (F.starAt c h₁ (carry P γ w)) :=
    pullH_comp_apply ℚ k β z
  exact Eq.mp (congrArg₂ (fun l r => Across ml mr (t := t) l r) a b) v

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.smooth_across
