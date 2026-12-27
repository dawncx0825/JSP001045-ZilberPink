import JSP1045.PrymDivGauge

/-! Construction of a filtered, logarithmic lattice over a principal
boundary. The output is algebraic, so both the differential equation
and nilpotent residue specialize to all other slices. -/
noncomputable section
set_option maxHeartbeats 130000
namespace JSP1045.Prym.Lattice
open Matrix Filter Topology
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.ZilberPink
open Coefficients FlagGeneration.LogLattice
open scoped Matrix.Norms.Operator

variable {A n : Type} [CommRing A] [DecidableEq n] [Fintype n]
    {t : A} {σ : A →+* ℂ} {e : ℂ → A →+* ℂ} {k : ℕ}
    {P : ℂ → GL n ℂ} {U : Matrix n n A} {δ : A → A}

def Euler {n : Type} [Fintype n] [DecidableEq n] (e : ℂ → A →+* ℂ) (δ : A → A) :=
  ∀ D : Matrix n n A, ∀ᶠ z in high, HasDerivAt (fun w => D.map (e w))
    (tau • (D.map δ).map (e z)) z

def Equation (P : ℂ → GL n ℂ) (e : ℂ → A →+* ℂ) (k : ℕ) (U : Matrix n n A) :=
  ∀ᶠ z in high, HasDerivAt (fun w => (P w).val)
    ((P z).val * (tau • ((q z ^ k)⁻¹ • U.map (e z)))) z

structure Logarithmic (t : A) (σ : A →+* ℂ) (κ : n → ℤ)
    (δ : A → A) (k : ℕ) (U : Matrix n n A) where
  D : Matrix n n A
  m : ℕ
  l : ℕ
  a : A
  C : Matrix n n A
  nz : σ a ≠ 0
  det : D.det = t ^ l * a
  shift : ShiftGE κ κ 0 D
  identity : numerator (t ^ k) U D (D.map δ) m = t ^ (k+l) • C
  nil : IsNilpotent (C.map σ)

theorem logarithmic (u : Axis t σ e) (ht : ∀ x, σ x = 0 → t ∣ x)
    (κ : n → ℤ) {G : ExponentialGauge n} (hg : G.d = 1)
    (o : Orbit G P) (d : Euler (n := n) e δ) (v : Equation P e k U) :
    Nonempty (Logarithmic t σ κ δ k U) := by
  obtain ⟨D,m,l,a,R,ha,det,ge,r,s⟩ := prepare_orbit u κ o
  obtain ⟨C,eq,nil⟩ := descend u ht r s (corrected G P D m e) hg ha
    (gauge_eq m det ((u.regular a).tends.eventually_ne ha) u.time v (d D))
  exact ⟨⟨D,m,l,a,C,ha,det,ge,eq,nil⟩⟩

theorem Logarithmic.specialize {κ : n → ℤ} (L : Logarithmic t σ κ δ k U)
    (u : ∀ᶠ z in high, e z t = q z) (nz : ∀ᶠ z in high, e z L.a ≠ 0)
    (d : Euler (n := n) e δ) (v : Equation P e k U) :
    ∀ᶠ z in high, HasDerivAt (change e L.D L.m (fun w => (P w).val))
      (change e L.D L.m (fun w => (P w).val) z *
        (tau • ((e z L.a)⁻¹ • L.C.map (e z)))) z := by
  filter_upwards [gauge_eq L.m L.det nz u v (d L.D),u] with z h eq
  rw [L.identity,mat_map_smul,map_pow,eq,mul_inv,smul_smul _ (q z ^ _)] at h
  rw [mul_right_comm,inv_mul_cancel₀ (pow_ne_zero _ (q_ne z)),one_mul] at h
  exact h

end JSP1045.Prym.Lattice
#print axioms JSP1045.Prym.Lattice.logarithmic
#print axioms JSP1045.Prym.Lattice.Logarithmic.specialize
