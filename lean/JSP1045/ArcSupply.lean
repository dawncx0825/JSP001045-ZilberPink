import JSP1045.ArcDetection

/-! An individually parametrized supply of algebraic path tests.
The only spanning condition is pointwise detection of nonzero classes. -/
noncomputable section
namespace JSP1045.PanelGrowth

open AlgebraicGeometry CategoryTheory Matrix Module Set Opposite _root_.Topology Filter
open OAI.NumberTheory.Transcendence Geo Cell
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData

variable {H : Hall} {n : Type} {X : Cell (SchFT H.A)} {d : n → X.HN 1}

structure ArcSupply (H : Hall) (A : Type) [SACoord A] [TopologicalSpace A]
    {X : Cell (SchFT H.A)} (d : n → X.HN 1) where
  p : n → PathFamily H A 1
  same (j k z) : (p j).ok z → (p k).ok z
  arc (z : H.Pt × A) : (∀ j, (p j).ok z) → Arc X z.1.toRingHom
  forms (z h j) : (arc z h).Reads (d j)
    (fun t => (p j).integrand 0 (z,t)) ((p j).correction 0 z)
  detects (x : H.Pt) (v : X.HB (Sp.pt x.toRingHom) ℂ 1) :
    v ≠ 0 → ∃ a h, (arc (x,a) h).test v ≠ 0

namespace ArcSupply

variable {A : Type} [SACoord A] [TopologicalSpace A]
  [Fintype n] (u : ArcSupply H A d)

local notation "J" => Fin (Fintype.card n)
local notation "T" => H.Pt × (Fin (Fintype.card n) → A)

def allowed : Set T := {z | ∀ i j, (u.p j).ok (z.1,z.2 i)}

theorem allowed_open : IsOpen u.allowed := by
  simp only [allowed, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (u.p j).opens.preimage (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))

theorem allowed_sa : SA univ (fun z => z ∈ u.allowed) := by
  apply SA.forall_finite
  intro i
  apply SA.forall_finite
  intro j
  exact (u.p j).sa.comp (show SA univ (fun z : T => (z.1,z.2 i)) from by sadef)

def path (z : u.allowed) (i : J) : Arc X z.val.1.toRingHom :=
  u.arc (z.val.1,z.val.2 i) (z.prop i)

def good (z : u.allowed) : Prop := Function.Injective (fun v i => (u.path z i).test v)

def full : Set T := Subtype.val '' {z | u.good z}

set_option maxHeartbeats 500000 in
theorem covers [HBFinite] [Nonempty n] (q : Marking H n X 1) (x : H.Pt) :
    ∃ a, (x,a) ∈ u.full := by
  obtain ⟨s,rfl⟩ := H.surjective x
  let R := {a : A | ∀ j, (u.p j).ok (H.loc s,a)}
  let j : n := Classical.ofNonempty
  obtain ⟨b,hb⟩ := (u.p j).covers (H.loc s)
  have : Nonempty R := ⟨⟨b,fun l => u.same j l _ hb⟩⟩
  let B := X.castBasis (H.seat (H.loc s)) 1 ℚ ℂ (q.b s)
  let f := fun a : R => (u.arc (H.loc s,a.val) a.prop).test
  have det : ∀ v : X.HB (H.seat (H.loc s)) ℂ 1, v ≠ 0 → ∃ a, f a v ≠ 0 := by
    intro v hv
    obtain ⟨a,h,ha⟩ := u.detects _ v hv
    exact ⟨⟨a,h⟩,ha⟩
  obtain ⟨a,ha⟩ := detect_subfamily f det (finrank_eq_card_basis B).le
  exact ⟨fun i => (a i).val, ⟨(H.loc s,fun i => (a i).val),fun i => (a i).prop⟩,ha,rfl⟩

local notation "g" => Prod.map H.loc (id : (Fin (Fintype.card n) → A) → _)
local notation "pt" s:arg => H.seat (H.loc s)

def tests (q : Marking H n X 1) (z : g ⁻¹' u.allowed) : Matrix J n ℂ :=
  .of fun i r => (u.path (u.allowed.restrictPreimage g z) i).test
    (X.castB (pt z.val.1) 1 ℚ ℂ (q.b z.val.1 r))

theorem test_injective [HBFinite] (q : Marking H n X 1) (z : g ⁻¹' u.allowed) :
    u.good (u.allowed.restrictPreimage g z) ↔ Function.Injective (u.tests q z).mulVec := by
  let b := X.castB (pt z.val.1) 1 ℚ ℂ ∘ q.b z.val.1
  let r := u.allowed.restrictPreimage g z
  have e (y : n → ℂ) :
      u.tests q z *ᵥ y = fun i => (u.path r i).test (Fintype.linearCombination ℂ b y) := by
    ext i
    let L : X.HB (pt z.val.1) ℂ 1 →ₗ[ℂ] ℂ := (u.path r i).test
    change ∑ j, L (b j) * y j =
        L (Fintype.linearCombination ℂ b y)
    simp only [Fintype.linearCombination_apply,map_sum,map_smul,
      smul_eq_mul,mul_comm]
  have hb := (cast_basis (q.b z.val.1)).bijective_linearCombination
  constructor
  · intro h a c hc
    rw [e,e] at hc
    exact hb.injective (h hc)
  · intro h a c hc
    obtain ⟨x,rfl⟩ := hb.surjective a
    obtain ⟨y,rfl⟩ := hb.surjective c
    have hxy : u.tests q z *ᵥ x = u.tests q z *ᵥ y := by rw [e,e]; exact hc
    rw [h hxy]

end ArcSupply
end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.ArcSupply.test_injective
#print axioms JSP1045.PanelGrowth.ArcSupply.covers
