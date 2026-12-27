import JSP1045.PrymPolarDisk
import JSP1045.PrymPolarClear
import OAI.NumberTheory.Transcendence.Exponential.Siegel.MatrixAnalytic

/-! A single polarization and a single algebraic numerator and
denominator. The extra clause is reserved for positivity and the
Hodge action, which are real analytic continuation problems. -/
noncomputable section
namespace JSP1045.Prym.Polar
open AlgebraicGeometry Matrix Module
open OAI.NumberTheory.Transcendence Cell MumfordTate Groups PeriodBounds.GeometricFamilies
  PeriodBounds.MarkedSystems MatrixAnalytic
open scoped Matrix.Norms.Elementwise

variable {p : ℕ} [Fact p.Prime] {H : Hall}
    {n : Type} [DecidableEq n] [Fintype n] {V : Panel p H n}

lemma pairing_analytic (snd : V.Sound) (i : ℤ) (B : Matrix n n ℚ)
    {g : ℂ → H.Mark} {z : ℂ} (hg : Glass g z) (a b : n) :
    AnalyticAt ℂ (fun t => pairing V i B (g t) a b) z := by
  have h : AnalyticAt ℂ (fun t => (V.P (g t)).val) z :=
    analyticAt_matrix_iff.mpr (analyticAt_op_iff.mp (snd.analyticAt hg))
  have c : AnalyticAt ℂ (fun _ : ℂ => B.map (algebraMap ℚ ℂ)) z := analyticAt_const
  exact analyticAt_const.mul (((h.matrix_transpose.matrix_mul c).matrix_mul h).matrix_apply a b)

def Equation (V : Panel p H n) (i : ℤ) (B : Matrix n n ℚ) (d : H.A) (b : Matrix n n H.A)
    (u : H.Mark) : Prop := b.map (H.eval u) = H.eval u d • pairing V i B u

theorem equation_continues (snd : V.Sound) (i : ℤ) (B : Matrix n n ℚ) (d : H.A)
    (b : Matrix n n H.A) : Continues (H := H) (Equation V i B d b) := by
  intro D o c g hol W big sub h z hz
  apply Matrix.ext
  intro a r
  have eq : Set.EqOn (fun t => H.eval (g t) (b a r))
      (fun t => H.eval (g t) d * pairing V i B (g t) a r) W :=
    fun _ ht => congrArg (fun A : Matrix n n ℂ => A a r) (h _ ht)
  exact identity big sub o c (fun t ht => ((hol t ht).hol _).restrictScalars)
    (fun t ht => (((hol t ht).hol d).mul (pairing_analytic snd i B (hol t ht) a r)).restrictScalars) eq hz

theorem uniform (snd : V.Sound) (i : ℤ)
    (pol : ∀ u, (data V u (field u)).Polarizable weilParam ((archTate (field u)).linePow (-i)))
    (C : Matrix n n ℚ → H.Mark → Prop)
    (hc : ∀ B, Continues (H := H) (C B))
    (hp : ∀ B u, (data V u (field u)).IsPolarization weilParam
      ((archTate (field u)).linePow (-i)) (B.map (algebraMap ℚ ℂ)) → C B u) :
    ∃ (B : Matrix n n ℚ) (d : H.A) (b : Matrix n n H.A) (u : H.Mark),
      H.eval u d ≠ 0 ∧ (∀ x, Equation V i B d b x) ∧ ∀ x, C B x := by
  have := countable H
  have : Countable (Matrix n n ℚ) := inferInstanceAs (Countable (n → n → ℚ))
  have : Countable (Matrix n n H.A) := inferInstanceAs (Countable (n → n → H.A))
  let J := Matrix n n ℚ ⊕ (Matrix n n ℚ × H.A × Matrix n n H.A)
  let P : J → H.Mark → Prop := Sum.elim C fun q => Equation V i q.1 q.2.1 q.2.2
  have cont (j : J) : Continues (H := H) (P j) := by
    rcases j with a|⟨B,d,b⟩
    · exact hc a
    · exact equation_continues snd i B d b
  obtain ⟨u,hu⟩ := generic (H := H) P cont
  obtain ⟨B,d,b,pp,ne,e⟩ := witness V i u (pol u)
  exact ⟨B,d,b,u,ne,hu (.inr (B,d,b)) e,hu (.inl B) (hp B u pp)⟩

end JSP1045.Prym.Polar
#print axioms JSP1045.Prym.Polar.uniform
