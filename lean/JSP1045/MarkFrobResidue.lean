import JSP1045.MarkFrobSupport
import JSP1045.MarkFrobBoundary
import OAI.NumberTheory.Transcendence.Deep.Et.Finite

/-! The localization sequence of the boundary, first with finite
coefficients and then with dyadic coefficients. -/
noncomputable section
set_option maxHeartbeats 21000
namespace JSP1045.FrobWeight
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Deep PeriodRelations CycleClass EtaleSupport

lemma shift_at_levels {p q : ℕ} [Fact p.Prime] {A B : ATower.{1} p} [∀ n, Finite (A n)]
    (f : A.Hom B) (g : B.Hom B)
    (h : ∀ n x, g.f n x - q • x ∈ Set.range (f.f n)) : ShiftTower q f g := by
  intro v
  obtain ⟨c,x,rfl⟩ := B.exists_smul_toRat v
  have hv : g.lim x - q • x ∈ Set.range f.lim := by
    apply (f.mem_range_lim _).mpr
    intro n
    exact h n (x n)
  obtain ⟨y,hy⟩ := hv
  refine ⟨c • A.toRat y,?_⟩
  rw [map_smul,map_smul,ATower.Hom.rat_toRat,ATower.Hom.rat_toRat,
    hy,map_sub,map_nsmul,Nat.cast_smul_eq_nsmul,smul_sub,smul_comm]

variable {n q : ℕ} {X : SchFT ℂ} [Smooth X.π] [LocalEtaleClass]
    {U : Scheme.{0}} {t : Set X.X}
    (j : U ⟶ X.X) [IsOpenImmersion j] (e : Set.range j = (closure t)ᶜ)
    (σ : ℂ ≃+* ℂ) (f : X.X ⟶ X.X) [IsOpenImmersion f] (g : U ⟶ U)
    (hs : f ≫ X.π = X.π ≫ Sp.map σ.toRingHom) (w : j ≫ f = g ≫ j)
    (χ : (cyclotomicCharacter ℂ 2 σ).val * q = 1)
    (ht : t.Finite) (hd : ∀ x ∈ t, 1 ≤ Order.coheight x)
    (hf : ∀ x ∈ t, f ⁻¹' closure {x} = closure {x})

include e hs w χ ht hd hf

lemma boundary_level (x : Et.cohom (ZMod (2^n)) U 1) :
    Et.pullH (ZMod (2^n)) g 1 x - q • x ∈ Set.range (Et.pullH (ZMod (2^n)) j 1) := by
  obtain ⟨z⟩ := KummerRoot.nonempty_of_sepClosed (show ((2^n:ℕ) : ℂ) ≠ 0 by exact_mod_cast (show 2^n ≠ (0:ℕ) by positivity))
  obtain ⟨hD,h⟩ := support_scalar (X := X) z σ f hs χ ht hd hf
  apply (exact_right j e (show (1:ℤ)+1=2 from rfl) _).mp
  rw [map_sub,map_nsmul,← pull_δ f g j j w e e hD.le,h hD.le,Nat.cast_smul_eq_nsmul,sub_self]

theorem boundary_shift [EtFinite] : Shift q (Et.pullQ 2 1 j) (Et.pullQ 2 1 g) := by
  have : ∀ n, Finite (Et.tower X.X 2 1 n) := fun n =>
    EtFinite.finite X.π (n := 2^n) 1
  exact shift_at_levels (q := q) (Et.pullTower 2 1 j) (Et.pullTower 2 1 g)
    (fun _ x => boundary_level (X := X) j e σ f g hs w χ ht hd hf x)

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.boundary_shift
