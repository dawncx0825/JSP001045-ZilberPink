import JSP1045.PrymFlexibleTwist
import JSP1045.PrymSpanConjugate
import JSP1045.PrymDivBasic

/-! Transfer the two arithmetic identities to the final curve family,
retaining the scalar character over its coefficient base. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory SFT Function Matrix
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
local notation "L₂" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L₂

variable [Current] {m n l : Type} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
    [Fintype n] [DecidableEq n] {S U : Hall} {b : CurveInduction S}
    {o : Hom U b.Y.H} {z : o.ψ b.t = 0} (u : Pass U S)
    (a : Bank.Arc b o z (U.loc U.zero)) (R : ArithmeticSystem 2 (b.star.U.H) n)

def Bank.Relayed (P : ArithmeticSystem 2 U l) (G : (n → L₂) → (l → L₂) → Prop) : Prop :=
  (∀ x w, G x w → ∀ t : L₂, G (x + t • (((R.tr _ _ a.inertia)⁻¹.val - 1) *ᵥ x)) w) ∧
  ∃ (C : Factor S) (W : Hall) (d : Pass W U) (pt : d.lift W.zero = U.zero),
    d.ψ.Etale ∧ d.ψ.Finite ∧ Surjective d.lift ∧
    ∀ (r : W.Anchor) x w, G x w →
      G (algebraMap ℤ_[2] L₂ ((C.pull u.toHom).tr (Ray.based d pt r)).val •
        ((R.tr _ _ (a.up a (Ray.based d pt r))).val *ᵥ x))
        (((P.pull d).onAnchor r).val *ᵥ w)

omit [Current] in
private lemma transport_scaled {F : Hall} {Y : ArithmeticSystem 2 F m} {s : F.Mark}
    (C : Factor F) (q : F.Route (F.loc s) (F.loc s)) (D : Matrix m n ℚ)
    {c : ℤ_[2]ˣ} (e : C.tr q = c) {T : GL n L₂}
    (eq : D.map ρ * T.val = (Y.tr _ _ q).val * D.map ρ)
    (x : n → L₂) :
    ((C.system Y).tr _ _ q).val *ᵥ (D.map ρ *ᵥ x) =
      D.map ρ *ᵥ (algebraMap ℤ_[2] L₂ c.val • (T.val *ᵥ x)) := by
  rw [Factor.system_val,e,Matrix.smul_mulVec,Matrix.mulVec_smul,mulVec_mulVec,mulVec_mulVec,eq]

namespace NodeOrbit.Star
variable {K T J V : Hall} {I : Type} {X : SNC K.A}
    {z₀ : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z₀ N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {M' : Moving (completed F.Z) (unmarked (completed F.Z)) N (Sp.pt F.a.J.a.toRingHom)}
    {G : Family (K := F.a.J) M'} {e : Pass V G.a.J} (A : Star G e) (he : e.Principal)
    (g : Pass T A.S) (p : Pass T J) (j : Pass S T)
    (Q : ArithmeticSystem 2 J l) (B : ArithmeticSystem 2 A.C.star.U.H m)
    (v : A.sourceRay he g ((j.comp u).lift U.zero))
    (D : Matrix m n ℚ)
    (hi : D.map ρ * (R.tr _ _ a.inertia).val = (B.tr _ _ v.inertia).val * D.map ρ)
    (ht : ∀ (W : Hall) (d : Pass W U) (pt : d.lift W.zero = U.zero) (r : W.Anchor),
      D.map ρ * (R.tr _ _ (a.up a (Ray.based d pt r))).val =
        (B.tr _ _ (v.up v (Ray.based ((j.comp u).comp d) (congrArg (j.comp u).lift pt) r))).val *
          D.map ρ)
    (H : (m → L₂) → (l → L₂) → Prop)

include hi ht in
theorem relay (h : A.returned he g p (j.comp u) Q B v H) :
    Bank.Relayed u a R ((Q.pull p).pull (j.comp u)) (fun x w => H (D.map ρ *ᵥ x) w) := by
  obtain ⟨sh,C,W,d,pt,et,fin,sur,tr⟩ := h
  refine ⟨?_,C.pull ((A.p.comp g).comp j).toHom,W,d,pt,et,fin,sur,?_⟩
  · intro x w hx t
    rw [Near.spanGraph.shear hi]
    exact sh _ _ hx _
  intro r x w hx
  have k := tr r _ _ hx
  have eq := transport_scaled (Y := B) (s := v.lift 1) (C.pull A.toBase)
    (v.up v (Ray.based ((j.comp u).comp d) (congrArg (j.comp u).lift pt) r)) D
    (A.anchor_twist he g C j u d pt v r) (T := R.tr _ _ (a.up a (Ray.based d pt r))) (ht W d pt r) x
  have k' := (congrArg (fun y => H y ((((Q.pull p).pull ((j.comp u).comp d)).onAnchor r).val *ᵥ w)) eq).mp k
  rw [← ArithmeticSystem.pull_comp (Q.pull p) (j.comp u) d]
  exact k'

end NodeOrbit.Star
end JSP1045.Prym
#print axioms JSP1045.Prym.NodeOrbit.Star.relay
