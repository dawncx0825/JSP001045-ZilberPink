import JSP1045.PrymTowerSlice
import JSP1045.PrymRayGraph

/-! Return to one prescribed ray of the marked center. The character
correction leaves transport along analytic paths of markings unchanged. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.NodeOrbit.Star
open AlgebraicGeometry CategoryTheory Function SFT Matrix Filter _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients FlagGeneration.CurveDetection
local notation "L" => ℚ_[2]

variable {K V : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {e : Pass V F.a.J} (A : Star F e) [Tangent.Current]
    {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (B : ArithmeticSystem 2 A.C.star.U.H m)
    {T : Hall} (g : Pass T A.S) {s : T.Mark} (b : A.atMark (g.lift s))

lemma track_twist (C : Factor V) {t : T.Mark} (a : A.atMark (g.lift t)) :
    Ray.along ((C.pull A.toBase).system B) g b a (Ray.track s t) =
      Ray.along B g b a (Ray.track s t) := by
  have eq := A.coefficient_twist C b a (g.sendLift s t (Ray.track s t))
  rw [Ray.track_send,Ray.track,Factor.sail] at eq
  apply Units.ext
  unfold Ray.along Ray.move
  rw [Factor.system_val,Ray.track_send,Ray.track,eq,Units.val_one,map_one,one_smul]

theorem return_anchor (Q : ArithmeticSystem 2 T n)
    (D : Submodule L (m → L)) (β : Matrix n m L)
    (h : ∃ C : Factor V, ∀ᶠ r in 𝓝 (1 : T.Route (T.loc s) (T.loc s)),
      SliceAction.compatible D β Q
        (Ray.action ((C.pull A.toBase).system B) g s b) r)
    {J : Hall} (j : Pass J T) (a : A.atMark (g.lift (j.lift J.zero)))
    (G : (m → L) → (n → L) → Prop)
    (path : ∀ v w, G ((Ray.along B g b a
        (Ray.track s (j.lift J.zero))).val *ᵥ v) w ↔ v ∈ D ∧ β *ᵥ v = w) :
    ∃ (C : Factor V) (U : Hall) (f : Pass U J) (pt : f.lift U.zero = J.zero),
      f.ψ.Etale ∧ f.ψ.Finite ∧ Surjective f.lift ∧
      ∀ (r : U.Anchor) v w, G v w →
        G ((((C.pull A.toBase).system B).tr _ _
          (a.up a (g.sendLift (j.lift J.zero) (j.lift J.zero) (Ray.based (j.comp f) (congrArg j.lift pt) r)))).val *ᵥ v)
          (((Q.pull (j.comp f)).onAnchor r).val *ᵥ w) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  apply Ray.refine_anchor ((C.pull A.toBase).system B) g b Q D β hC j a G
  rw [A.track_twist B g b]
  exact path

end JSP1045.Prym.NodeOrbit.Star
#print axioms JSP1045.Prym.NodeOrbit.Star.return_anchor
