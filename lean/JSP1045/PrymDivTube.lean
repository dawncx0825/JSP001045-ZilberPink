import JSP1045.PrymDivLinks

/-! Tubes for the pencil in the full coefficient space. -/
noncomputable section
set_option maxHeartbeats 95000
namespace JSP1045.Prym.BranchSystem
open AlgebraicGeometry CategoryTheory Scheme Set Filter SFT
open OAI.NumberTheory.Transcendence Analytic MumfordTate.M.Pencil

variable {X : SchFT ℂ} {L : X.X.Line} {s h : X.X.Raw} (W : BranchSystem L s h X.π)

lemma cont_eval {ι : Type} (p : MvPolynomial ι ℂ) :
    Continuous (fun u => MvPolynomial.eval u p) := by
  induction p using MvPolynomial.induction_on with
  | C => simp only [MvPolynomial.eval_C]; exact continuous_const
  | add _ _ h k => simp only [map_add]; exact h.add k
  | mul_X _ i h => simp only [map_mul,MvPolynomial.eval_X]; exact h.mul (continuous_apply i)

open Polynomial in
lemma tube [Smooth X.π] (hd : ∀ x, X.π.rdim x = 1) (v : W.ι → ℂ) :
    ∃ d : MvPolynomial W.ι ℂ, d ≠ 0 ∧
      Tube (W.openLines v) {u | MvPolynomial.eval u d ≠ 0} := by
  obtain ⟨q,hq,good⟩ := eventually_generalCoefficients.mp (W.general_good hd)
  let f := MvPolynomial.eval₂Hom (C.comp (MvPolynomial.C : ℂ →+* MvPolynomial W.ι ℂ))
    (fun i => C (MvPolynomial.X i) + Polynomial.X * C (MvPolynomial.C (v i)))
  have ev (u : W.ι → ℂ) (z : ℂ) : (f q).eval₂ (MvPolynomial.eval u) z =
      MvPolynomial.eval (u + z • v) q := by
    have he : (eval₂RingHom (MvPolynomial.eval u) z).comp f =
        MvPolynomial.eval (u + z • v) := by
      ext i <;> simp [f]
      exact mul_comm _ _
    exact RingHom.congr_fun he q
  have hn : f q ≠ 0 := by
    intro h
    apply hq
    exact MvPolynomial.funext fun u => by simpa [h] using (ev u 0).symm
  exact tube_of_polynomial (W.openLines v) MvPolynomial.eval cont_eval (f q) hn
    fun u z h => by rw [ev]; exact by_contra fun a => h (good _ a)

structure Linked (u v : W.ι → ℂ) : Prop extends W.Pencil u v where
  cofinite : {z : ℂ | u + z • v ∉ W.good}.Finite
  links (x y : (W.away v).ratPt) (hx : x ∈ W.critical u v) (hy : y ∈ W.critical u v) :
    ∃ p : Path (u + W.time u v x • v) (u + W.time u v y • v),
      ∃ r : ℝ, 0 < r ∧ ∀ t (z : ℂ), z ≠ 0 → ‖z‖ < r → p t + z • v ∈ W.good

lemma general_linked [Connectivity] [Smooth X.π] [IsProper X.π] [IrreducibleSpace X.X]
    (hd : ∀ x, X.π.rdim x = 1) :
    ∀ᶠ v in generalCoefficients W.ι ℂ, ∀ᶠ u in generalCoefficients W.ι ℂ, W.Linked u v := by
  filter_upwards [W.general_pencil hd two_ne_zero] with v pv
  obtain ⟨d,hne,ht⟩ := W.tube hd v
  filter_upwards [pv,eventually_eval_ne_zero hne] with u p hu
  refine ⟨p,ht.cofinite u hu,?_⟩
  intro x y hx hy
  obtain ⟨γ,hγ⟩ := W.joined_bad hu hx hy
  obtain ⟨r,hr,ok⟩ := ht.along γ (fun t => (hγ t).1) (fun t => (hγ t).2)
  let a : ((W.ι → ℂ) × ℂ) → (W.ι → ℂ) := fun w => w.1 + w.2 • v
  refine ⟨γ.map (show Continuous a by unfold a; fun_prop),r,hr,?_⟩
  intro t z hz h
  change (γ t).1 + (γ t).2 • v + z • v ∈ W.good
  rw [add_assoc,← add_smul]
  exact ok t z hz h

end JSP1045.Prym.BranchSystem
#print axioms JSP1045.Prym.BranchSystem.general_linked
