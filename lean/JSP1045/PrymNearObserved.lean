import JSP1045.PrymNearRead
import JSP1045.PrymNearScopes
import JSP1045.PrymDivBasicExists
import OAI.NumberTheory.Transcendence.Curves.PathTopology

/-! Transport of the graph of specialization along arbitrary paths.
The first coordinate uses the actual tangential lift. -/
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
    (M : AntiMarking P.curve P.flip B)
    (A : Z.Scope F E o f x) (C : Z.Scope F E o f y)
    (η : (n → ℚ) → Z.relAt E (f x))
    (θ : (n → ℚ) → Z.relAt E (f y))
    {a : AtRay Z.C o zero x} {b : AtRay Z.C o zero y}
    {ε : ℝ}

variable [Current] [StiffGeometry] (dim : ∀ x, X.U.π.rdim x = 1)
    (base : ∀ x, Z.pointBase (Z.C.Y.H.seat (o.pt x)) = f x)

include base dim in
omit [Current] in
theorem scope_exists (F : WholeCover Z.W Z.u Z.C) (E : Z.Split) (zero : o.ψ Z.C.t = 0)
    (x : D.Pt) : Nonempty (Z.Scope F E o f x) := by
  obtain ⟨U,hU,g⟩ := local_steps dim base F E zero x
  obtain ⟨A,_⟩ := g x x (Path.refl x) (by rintro _ ⟨i,rfl⟩;exact mem_of_mem_nhds hU)
  exact ⟨A⟩

include dim in
theorem Scope.available (zero : o.ψ Z.C.t = 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ a : AtRay Z.C o zero x, A.RunsAt ε a := by
  have st := Scope.constant dim zero A A
  filter_upwards [Scope.Step.available (zero := zero) A A st] with ε h
  obtain ⟨a,_,ha,_⟩ := h
  exact ⟨a,ha⟩

include base dim in
theorem Scope.observed_iff (a : AtRay Z.C o zero x) (v : m → L₂) (w : n → L₂) :
    observed c M η a v w ↔ A.accept c M η a v w := by
  refine ⟨fun h => h A,fun h U => ?_⟩
  have st := Scope.constant dim zero A U
  have flat (k : n → ℚ) :
      (Z.split_stable E dim f).rel.tr ℚ 1 (Path.Homotopic.Quotient.mk (Path.refl x)) (η k) =
        η ((1 : Matrix n n ℚ) *ᵥ k) := by
    rw [one_mulVec]
    change (Z.split_stable E dim f).rel.tr ℚ 1 (.refl x) (η k) = _
    rw [Cell.Stiff.tr_refl] <;> rfl
  have q := Scope.Step.transfer c M A U η η dim base st 1 flat a a v w h
  have e : a.up a (D.sail (Path.Homotopic.Quotient.mk (Path.refl x))) = .refl _ := by
    change a.up a (D.sail (.refl x)) = _
    rw [D.sail_refl]
    exact (baseEdge Z.C o zero).up_refl a.runs
  rw [e,B.tr_refl,Units.val_one,one_mulVec,Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _),one_mulVec] at q
  exact q

include base in
theorem observed_transport (zero : o.ψ Z.C.t = 0) :
    ∀ (x y : D.Pt) (p : Path.Homotopic.Quotient x y)
      (η : (n → ℚ) → Z.relAt E (f x)) (θ : (n → ℚ) → Z.relAt E (f y)) (R : Matrix n n ℚ),
      (∀ w, (Z.split_stable E dim f).rel.tr ℚ 1 p (η w) = θ (R *ᵥ w)) →
      ∀ (a : AtRay Z.C o zero x) (b : AtRay Z.C o zero y)
      (v : m → L₂) (w : n → L₂), observed c M η a v w →
      observed c M θ b ((B.tr _ _ (a.up b (D.sail p))).val *ᵥ v) (R.map ρ *ᵥ w) := by
  apply Curves.path_induction
  · intro x y z p q h k η θ R flat a b v w hv
    obtain ⟨d⟩ := Bank.basic_exists (b := Z.C.toCurveInduction) o zero y
    let ξ := (Z.split_stable E dim f).rel.tr ℚ 1 p ∘ η
    have hξ (i : n → ℚ) : (Z.split_stable E dim f).rel.tr ℚ 1 p (η i) =
        ξ ((1 : Matrix n n ℚ) *ᵥ i) := by rw [one_mulVec] <;> rfl
    have h' := h η ξ 1 hξ a d v w hv
    rw [Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _),one_mulVec] at h'
    have kξ (i) : (Z.split_stable E dim f).rel.tr ℚ 1 q (ξ i) = θ (R *ᵥ i) :=
      ((Z.split_stable E dim f).rel.tr_trans_apply ℚ 1 p q (η i)).symm.trans (flat i)
    have e : a.up b (D.sail (p.trans q)) =
        (a.up d (D.sail p)).trans (d.up b (D.sail q)) := by
      rw [D.sail_trans]
      exact (baseEdge Z.C o zero).up_trans a.runs d.runs b.runs _ _
    rw [e,B.tr_trans _ (d.lift 1),Units.val_mul,← mulVec_mulVec]
    exact k ξ θ R kξ d b _ _ h'
  intro x
  obtain ⟨U,hU,l⟩ := local_steps dim base F E zero x
  refine ⟨U,hU,fun y z p hp η θ R flat a b v w hv => ?_⟩
  obtain ⟨A,C,step⟩ := l y z p hp
  apply (Scope.observed_iff c M C θ dim base b _ _).mpr
  exact Scope.Step.transfer c M A C η θ dim base step R flat a b v w (hv A)

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.observed_transport
