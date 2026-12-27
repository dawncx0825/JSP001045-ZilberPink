import JSP1045.PrymRayKernel

/-! Extend a single-ray comparison to every ray and every route on
the same edge. A path in the marking space identifies the Betti
coordinates at the two marks and the up functor transports the
comparison matrix. No continuous choice of marked rays is necessary. -/
noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym
open Matrix Function OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
local notation "K" => ℚ_[2]
local notation "Loops" => Path.Homotopic.Quotient

variable [Current] {H U : Hall} {E : Edge H.A U.A} {m n : Type}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (B : ArithmeticSystem 2 U m)

namespace Ray
variable {s t v : H.Mark}

abbrev At (E : Edge H.A U.A) (s : H.Mark) := MarkedRay U E (H.loc s).toRingHom

def move (s t : H.Mark) (a : At (U := U) (H := H) E s) (b : At (U := U) (H := H) E t)
    (r : H.Route (H.loc s) (H.loc t)) := B.tr _ _ (a.up b r)

lemma trans (s t v : H.Mark) (a : At (U := U) (H := H) E s) (b : At (U := U) (H := H) E t)
    (c : At (U := U) (H := H) E v) (p : H.Route (H.loc s) (H.loc t))
    (q : H.Route (H.loc t) (H.loc v)) :
    move B s v a c (p.trans q) = move B t v b c q * move B s t a b p := by
  have e : a.up c (p.trans q) = (a.up b p).trans (b.up c q) :=
    E.up_trans a.runs b.runs c.runs p q
  exact (congrArg (B.tr _ _) e).trans (B.tr_trans _ _ _ _ _)

lemma refl (s : H.Mark) (a : At (U := U) (H := H) E s) :
    move B s s a a (.refl _) = 1 := by
  have e : a.up a (Site.FPath.refl _) = .refl _ := E.up_refl a.runs
  exact (congrArg (B.tr _ _) e).trans (B.tr_refl _)

def track (s t : H.Mark) := H.sail
  ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath s t)).map H.loc)

omit [Current] in
lemma track_self (s : H.Mark) : track s s = .refl _ := by
  unfold track
  rw [show Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath s s) = Path.Homotopic.Quotient.refl s from Subsingleton.elim ..]
  simp

theorem propagate (P : ArithmeticSystem 2 H n) (D : Factor H)
    (s : H.Mark) (a : At (U := U) (H := H) E s) (i : Matrix m n K)
    (eq : ∀ r : H.Route (H.loc s) (H.loc s), i * (P.tr s s r).val =
      algebraMap ℤ_[2] K (D.tr r).val • ((B.tr _ _ (a.up a r)).val * i)) :
    ∃ j : ∀ t : H.Mark, At (U := U) (H := H) E t → Matrix m n K,
      j s a = i ∧
      (∀ t b, j t b = (move B s t a b (track s t)).val * i) ∧
      ∀ t v b c (r : H.Route (H.loc t) (H.loc v)),
        j v c * (P.tr t v r).val =
          algebraMap ℤ_[2] K (D.tr r).val • ((move B t v b c r).val * j t b) := by
  refine ⟨fun t b => (move B s t a b (track s t)).val * i,?_,fun _ _ => rfl,?_⟩
  · dsimp only
    rw [track_self,refl,Units.val_one,Matrix.one_mul]
  intro t v b c r
  let q := ((track s t).trans r).trans (track s v).symm
  have slide : q.trans (track s v) = (track s t).trans r := by
    unfold q
    rw [Site.FPath.trans_assoc _ (track s v).symm,
      Site.FPath.symm_trans,Site.FPath.trans_refl]
  have e : move B s v a c (track s v) * move B s s a a q =
      move B t v b c r * move B s t a b (track s t) := by
    rw [← trans B s s v a a c,slide,trans B s t v a b c]
  have dp : D.tr q = D.tr r := by
    have ds : D.tr (track s v).symm = 1 := by
      have w := D.trans (track s v) (track s v).symm
      rw [Site.FPath.trans_symm,track,D.sail,mul_one] at w
      exact w.symm.trans (by simpa using D.sail (.refl _))
    unfold q
    rw [D.trans,D.trans,ds,track,D.sail,one_mul,mul_one]
  have pp : P.tr s s q = P.tr t v r := by
    unfold q
    rw [P.tr_trans s v s,P.tr_trans s t v,P.tr_symm]
    simp only [track,P.tr_sail,inv_one,one_mul,mul_one]
  have z : i * (P.tr t v r).val = algebraMap ℤ_[2] K (D.tr r).val •
      ((move B s s a a q).val * i) := by
    rw [← pp,← dp]
    exact eq q
  rw [Matrix.mul_assoc,z,Matrix.mul_smul,← Matrix.mul_assoc,← Units.val_mul,e,
    Units.val_mul,Matrix.mul_assoc]

end Ray
end JSP1045.Prym
#print axioms JSP1045.Prym.Ray.propagate
