import JSP1045.PrymDivLattice

/-! Removing poles over a principal boundary. A saturated limiting value
detects relations over the residue field. A logarithmic derivative can
have no pole there, and nilpotency descends over the whole boundary. -/
noncomputable section
set_option maxHeartbeats 125000
namespace JSP1045.Prym.Lattice
open Matrix Filter Topology
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.ZilberPink
open Coefficients FlagGeneration.LogLattice
open scoped Matrix.Norms.Operator

variable {A n : Type} [CommRing A] [DecidableEq n] [Fintype n]
    {t : A} {σ : A →+* ℂ} {e : ℂ → A →+* ℂ}
    {F M : ℂ → Matrix n n ℂ} {R N : Matrix n n ℂ}

omit [DecidableEq n] [Fintype n] in
lemma divide_matrix (ht : ∀ x, σ x = 0 → t ∣ x)
    {B : Matrix n n A} (h : B.map σ = 0) : ∃ C : Matrix n n A, B = t • C := by
  choose C hc using fun i j => ht (B i j) (congrArg (fun D => D i j) h)
  exact ⟨Matrix.of C, Matrix.ext fun i j => hc i j⟩

lemma Saturated.nilpotent (s : Saturated σ R) {B : Matrix n n A}
    (h : SemiconjBy R (B.map σ) N) (hn : IsNilpotent N) : IsNilpotent (B.map σ) := by
  obtain ⟨k,hk⟩ := hn
  refine ⟨k,?_⟩
  have eq : (B ^ k).map σ = B.map σ ^ k := map_pow σ.mapMatrix B k
  rw [← eq]
  apply s.mat
  rw [eq, (h.pow_right k).eq, hk, zero_mul]

lemma nilpotent_all (ht : ∀ x, σ x = 0 → t ∣ x) {C : Matrix n n A}
    (h : IsNilpotent (C.map σ)) {S : Type} [CommRing S] (f : A →+* S)
    (hf : f t = 0) : IsNilpotent (C.map f) := by
  obtain ⟨l,hl⟩ := h
  have eq : (C ^ l).map σ = 0 := (map_pow σ.mapMatrix C l).trans hl
  obtain ⟨D,hd⟩ := divide_matrix ht eq
  refine ⟨l,(map_pow f.mapMatrix C l).symm.trans ?_⟩
  rw [hd]
  ext i j
  simp [hf]

theorem remove (u : Axis t σ e) (ht : ∀ x, σ x = 0 → t ∣ x)
    (r : Reg F R) (s : Saturated σ R) (v : Reg (fun z => F z * M z) (N * R))
    (hn : IsNilpotent N) {a : A} {k : ℕ} {B : Matrix n n A}
    (eq : ∀ᶠ z in high, B.map (e z) = (q z ^ k * e z a) • M z) :
    ∃ C : Matrix n n A, B = t ^ k • C ∧ IsNilpotent (C.map σ) := by
  have identity (k : ℕ) (B : Matrix n n A)
      (eq : ∀ᶠ z in high, B.map (e z) = (q z ^ k * e z a) • M z) :
      R * B.map σ = ((0 : ℂ)^k * σ a) • (N * R) := by
    have p := (r.mul (u.matrix B)).unique
      (((u.regular (t^k * a)).smul v).congr (by
        filter_upwards [eq,u.time] with z hz et
        rw [hz, map_mul, map_pow, et, Matrix.mul_smul]))
    rw [map_mul, map_pow, u.zero] at p
    exact p
  induction k generalizing B with
  | succ k ih =>
      have p := identity _ B eq
      rw [zero_pow (Nat.succ_ne_zero k),zero_mul,zero_smul] at p
      obtain ⟨B',hb⟩ := divide_matrix ht (s.mat p)
      have hf : ∀ᶠ z in high, B'.map (e z) = (q z ^ k * e z a) • M z := by
        filter_upwards [eq,u.time] with z hz et
        apply smul_right_injective _ (q_ne z)
        dsimp only
        rw [smul_smul,← _root_.mul_assoc,← pow_succ',← hz,hb]
        ext i j
        simp [et]
      obtain ⟨C,hc,hnc⟩ := ih hf
      exact ⟨C,by rw [hb,hc,smul_smul,pow_succ'],hnc⟩
  | zero =>
      have p := identity _ B eq
      rw [pow_zero, one_mul, ← Matrix.smul_mul] at p
      exact ⟨B,by simp,s.nilpotent p (hn.smul _)⟩

end JSP1045.Prym.Lattice
#print axioms JSP1045.Prym.Lattice.remove
#print axioms JSP1045.Prym.Lattice.nilpotent_all
