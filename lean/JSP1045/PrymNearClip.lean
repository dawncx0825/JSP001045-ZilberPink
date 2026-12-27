import JSP1045.PrymNearScope
import JSP1045.PrymDivClockCut

/-! Truncate a radial mark and retain a connecting path in the marking space.
The tangential transport along that path is the identity. -/
noncomputable section
set_option maxHeartbeats 390000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter Topology
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent FlagGeneration.CurveDetection
open Central Near WholeCover Matrix
open scoped unitInterval

variable {K D : Hall} {X : SNC K.A} {ι : Type} {z : ι → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} (Z : MarkedSmoothing X z N) (F : WholeCover Z.W Z.u Z.C)
    (E : Z.Split) {P : InteriorCover Z.W Z.u Z.C}
    (c : SFT.Cart (Sp.map Z.C.star.loc.ψ) P.curve F.curve)
    (o : Hom D Z.C.Y.H) (f : C(D.Pt,(Sp Z.B.A).pt ℂ))

local notation "L₂" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L₂
local notation "Paths" => Path.Homotopic.Quotient

variable {Z F E o f}
    {x y : D.Pt} {zero : o.ψ Z.C.t = 0}
    {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {B : ArithmeticSystem 2 Z.C.star.U.H m}
    (A : Z.Scope F E o f x) (C : Z.Scope F E o f y)
    (η : (n → ℚ) → Z.relAt E (f x))
    (θ : (n → ℚ) → Z.relAt E (f y))
    {a : AtRay Z.C o zero x} {b : AtRay Z.C o zero y}
    {ε : ℝ}

open RayCut
variable [Current]

theorem Scope.shorter {δ : ℝ} (ha : A.RunsAt ε a) (hd : 0 < δ) (s : δ ≤ ε) :
    ∃ b : AtRay Z.C o zero x, A.RunsAt δ b ∧
      b.up a (.refl _) = Z.C.star.U.H.sail
        ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (b.lift 1) (a.lift 1))).map
          Z.C.star.U.H.loc) ∧
      ∃ (p : Path (b.lift 1) (a.lift 1)) (q : C(I,ℂ)), q 0 = δ ∧ q 1 = ε ∧
        (∀ i, q i ≠ 0 ∧ ‖q i‖ ≤ ε) ∧
        ∀ i, (Sp.map Z.C.star.loc.ψ).pt (Z.C.star.U.H.seat (Z.C.star.U.H.loc (p i))) =
          (A.axis.a.j (q i)).val := by
  have ep := hd.trans_le s
  let u : I := ⟨δ/ε,(div_pos hd ep).le,(div_le_one ep).mpr s⟩
  have h : 0 < u := div_pos hd ep
  have eq : u.val * ε = δ := div_mul_cancel₀ _ ep.ne'
  let b := clip a u h
  have hb : A.RunsAt δ b := by
    constructor <;> intro j
    · change a.ray.point (u*j) = _
      rw [ha.1,rayTime,show ((u*j:I):ℝ) = u.val * j.val from rfl,
        mul_comm u.val j.val,mul_assoc,eq]
      rfl
    change a.ray.z (u*j) = _
    rw [ha.2,show ((u*j:I):ℝ) = u.val * j.val from rfl,mul_comm u.val j.val,mul_assoc,eq]
  let d := Set.Icc.convexComb (u*1) 1
  have dc : Continuous d := Set.Icc.continuous_convexComb _ _
  have dh (t : I) : 0 < d t := lt_of_lt_of_le (pos_mul h zero_lt_one)
    (Set.Icc.le_convexComb unitInterval.le_one' t)
  let p : Path (b.lift 1) (a.lift 1) := {
    toFun := a.lift ∘ d
    continuous_toFun := a.cont.comp_continuous dc dh
    source' := by simp [d,b,clip]
    target' := by simp [d]
  }
  let q : C(I,ℂ) := ⟨fun i => rayTime ε (d i),by unfold rayTime;fun_prop⟩
  refine ⟨b,hb,?_,p,q,?_,?_,fun i => ⟨?_,norm_rayTime ep _⟩,?_⟩
  · rw [show Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (b.lift 1) (a.lift 1)) =
      Path.Homotopic.Quotient.mk p from Subsingleton.elim ..]
    let e := baseEdge Z.C o zero
    change e.up b.runs a.runs (.refl _) = _
    rw [← Tangent.sail_refl]
    refine Eq.trans ?_ (sail_forget Z.C.star.U.H (p.map Z.C.star.U.H.loc.continuous))
    apply e.up_sail _ _ _ _ (fun i => short a (d i))
    · simp [d,b,clip]
    · have eq : short a 1 = a.ray := by ext <;> simp [short]
      simp [d,eq]
    · exact fun i => runs a _ (dh i)
    · have ct : Continuous (fun z : I × I => d z.1 * z.2) :=
        (dc.comp continuous_fst).mul continuous_snd
      exact ⟨a.runs.cont.comp ct,a.runs.arg.comp ct.continuousOn (fun _ k => k)⟩
  · change rayTime ε (d 0) = _
    simp [d,rayTime,eq]
  · change rayTime ε (d 1) = _
    simp [d,rayTime]
  · change (↑((d i).val * ε) : ℂ) ≠ 0
    exact_mod_cast (mul_pos (show 0 < (d i).val from dh i) ep).ne'
  intro i
  have E := (ha.1 (d i)).symm.trans (a.loc _ (dh i))
  change _ = (A.axis.a.j (rayTime ε (d i))).val
  rw [← Sp.pt_toRingHom (A.axis.a.j (rayTime ε (d i))).val,E]
  exact Z.C.star.loc.seat _

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.Scope.shorter
