import JSP1045.PrymOpenRay
import JSP1045.PrymNearOpenPass
import JSP1045.PrymTowerReturn

/-! Return from an ambient ray to the ray of the smaller family,
where the comparison is observed directly. -/
noncomputable section
set_option maxHeartbeats 340000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory SFT Function Set Matrix
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open Central Near MarkedSmoothing
local notation "L₂" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L₂

variable {K T V J : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {M' : Moving (completed F.Z) (unmarked (completed F.Z)) N (Sp.pt F.a.J.a.toRingHom)}
    {G : Family (K := F.a.J) M'} {e : Pass V G.a.J} (A : Star G e) (he : e.Principal)
    (g : Pass T A.S) (u : Pass J F.a.J) (p : Pass T J)
    (dim : ∀ x, X.U.π.rdim x = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))

namespace Star
variable [Current]

variable {m l : Type} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
    {U : Hall} (f : Pass U T)

def returned (Q : ArithmeticSystem 2 J l)
    (B : ArithmeticSystem 2 A.C.star.U.H m) (v : A.sourceRay he g (f.lift U.zero))
    (H : (m → L₂) → (l → L₂) → Prop) : Prop :=
  (∀ x w, H x w → ∀ z : L₂, H (x + z • (((B.tr _ _ v.inertia)⁻¹.val - 1) *ᵥ x)) w) ∧
  ∃ (C : Factor V) (W : Hall) (d : Pass W U) (pt : d.lift W.zero = U.zero),
    d.ψ.Etale ∧ d.ψ.Finite ∧ Surjective d.lift ∧
    ∀ (r : W.Anchor) x w, H x w →
      H ((((C.pull A.toBase).system B).tr _ _
        (v.up v (Ray.based (f.comp d) (congrArg f.lift pt) r))).val *ᵥ x)
        ((((Q.pull p).pull (f.comp d)).onAnchor r).val *ᵥ w)

lemma returned_of_push (Q : ArithmeticSystem 2 J l)
    (B : ArithmeticSystem 2 A.C.star.U.H m) (v : A.sourceRay he g (f.lift U.zero))
    (H : (m → L₂) → (l → L₂) → Prop)
    (h : let b := A.pushRay he g v;
      (∀ x w, H x w → ∀ z : L₂, H (x + z • (A.residue B b *ᵥ x)) w) ∧
      ∃ (C : Factor V) (W : Hall) (d : Pass W U) (pt : d.lift W.zero = U.zero),
        d.ψ.Etale ∧ d.ψ.Finite ∧ Surjective d.lift ∧
        ∀ (r : W.Anchor) x w, H x w →
          H ((((C.pull A.toBase).system B).tr _ _
            (b.up b (g.sendLift (f.lift U.zero) (f.lift U.zero) (Ray.based (f.comp d) (congrArg f.lift pt) r)))).val *ᵥ x)
            ((((Q.pull p).pull (f.comp d)).onAnchor r).val *ᵥ w)) :
    A.returned he g p f Q B v H := by
  have eq : (A.pushRay he g v).inertia = v.inertia :=
    Bank.basicPush_inertia (b := A.C.toCurveInduction) (o := A.o) (o' := A.narrow g)
      A.zero g rfl v (g.loc_lift _).symm
  dsimp only at h
  refine ⟨?_,?_⟩
  · have sh := h.1
    unfold residue at sh
    rw [eq] at sh
    exact sh
  · obtain ⟨C,W',d,pt,et,fin,sur,tr⟩ := h.2
    refine ⟨C,W',d,pt,et,fin,sur,fun r x w hx => ?_⟩
    have q := tr r x w hx
    have e := OpenFace.push_up (Z := A.smoothing he) (o₀ := A.o)
      g rfl A.zero v v (Ray.based (f.comp d) (congrArg f.lift pt) r)
    change (A.pushRay he g v).up (A.pushRay he g v) _ = _ at e
    rw [e] at q
    exact q

end Star
end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.Star.returned_of_push
