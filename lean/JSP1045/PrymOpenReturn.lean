import JSP1045.PrymOpenCompare
import JSP1045.PrymOpenShear

/-! Arithmetic stability and the retained shear on a prescribed
anchored ray. -/
noncomputable section
set_option maxHeartbeats 440000
namespace JSP1045.Prym.NodeOrbit.Star
open AlgebraicGeometry CategoryTheory Function SFT Matrix Filter _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Cell
open OAI.AlgebraicGeometry.ZilberPink Coefficients FlagGeneration.CurveDetection
local notation "L" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L
local notation "Loops" => Path.Homotopic.Quotient

variable {K V : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {e : Pass V F.a.J} (A : Star F e) [Tangent.Current]
    {m n l : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype l] [DecidableEq l] (B : ArithmeticSystem 2 A.C.star.U.H m)
    {T : Hall} (g : Pass T A.S) {s : T.Mark} (b : A.atMark (g.lift s))

theorem open_return {P : ArithmeticSystem 2 V n}
    (sc : Scalars L (sailAction P (A.p.lift A.s)))
    {a : A.atMark A.s} {i : Matrix m n ℚ} {R : Matrix m m ℚ}
    (h : Ray.Test B (P.pull A.p) A.s a i R)
    {Y W : SchFT V.A} {u : W ⟶ Y} [AlgebraicGeometry.Etale W.π] [IsProjective W.π]
    {k : Marking V n (Cell.pair u) 1} (fr : k.DefinesArithmeticTransport P)
    {k₀ : Type} [Fintype k₀] {γ : Matrix n k₀ ℚ} (graph : GraphColumns k (A.p.lift A.s) γ)
    {J : Hall} (p : Pass T J) (hp : p.Principal)
    {Y' W' : SchFT J.A} {u' : W' ⟶ Y'} [AlgebraicGeometry.Etale W'.π] [IsProjective W'.π]
    {k' : Marking J l (Cell.pair u') 1} {Q : ArithmeticSystem 2 J l}
    (fr' : k'.DefinesArithmeticTransport Q) (inj : Injective (T.eval s))
    (sc' : Scalars L (sailAction Q (p.lift s))) 
    (G : (m → L) → (l → L) → Prop)
    (geom : ∀ q : Loops (T.loc s) (T.loc s), ∀ v w, G v w →
      G ((Ray.action B g s b (T.sail q)).val *ᵥ v) (((Q.pull p).tr s s (T.sail q)).val *ᵥ w))
    (ζ : (l → ℚ) → Prop)
    (kernel : ∀ w, ζ w → forgetB _ _ _ u' ((k'.b (p.lift s)).equivFun.symm w) = 0)
    {D : Submodule L (m → L)} {β : Matrix l m L}
    (data : Near.OpenData G (A.residue B b)
      ((Ray.move B A.s (g.lift s) a b (Ray.track A.s (g.lift s))).val * i.map ρ * γ.map ρ) ζ D β)
    {U : Hall} (j : Pass U T) (v : A.atMark (g.lift (j.lift U.zero)))
    (H : (m → L) → (l → L) → Prop)
    (path : ∀ x w, H ((Ray.along B g b v (Ray.track s (j.lift U.zero))).val *ᵥ x) w ↔ G x w) :
    (∀ x w, H x w → ∀ z : L, H (x + z • (A.residue B v *ᵥ x)) w) ∧
    ∃ (C : Factor V) (W : Hall) (f : Pass W U) (pt : f.lift W.zero = U.zero),
      f.ψ.Etale ∧ f.ψ.Finite ∧ Surjective f.lift ∧
      ∀ (r : W.Anchor) x w, H x w →
        H ((((C.pull A.toBase).system B).tr _ _
          (v.up v (g.sendLift (j.lift U.zero) (j.lift U.zero) (Ray.based (j.comp f) (congrArg j.lift pt) r)))).val *ᵥ x)
          ((((Q.pull p).pull (j.comp f)).onAnchor r).val *ᵥ w) := by
  have near := A.compare_open B g b sc h fr graph p hp fr' inj sc' G geom ζ kernel data
  have nil : R.map ρ * R.map ρ = 0 := by
    rw [← Matrix.map_mul,h.nil,Matrix.map_zero _ (map_zero _)]
  have n0 := Ray.nil_at B g s b a h.inertia nil
  exact ⟨A.shear_along B g b v n0 path data.shear,
    A.return_anchor B g b (Q.pull p) D β near j v H (fun x w => (path x w).trans (data.read _ _))⟩

end JSP1045.Prym.NodeOrbit.Star
#print axioms JSP1045.Prym.NodeOrbit.Star.open_return
