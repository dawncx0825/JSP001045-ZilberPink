import JSP1045.PrymDivPointed

/-! Disjoint simple zero divisors in the linear systems |L| and |L²|. -/
noncomputable section
set_option maxHeartbeats 40000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence Scheme.Hom Scheme.IdealSheafData

variable {k : Type} [Field k] {X : SchFT k}

lemma SimpleSection.chart {L : X.X.Line} {s : X.X.Raw} {I : X.X.IdealSheafData}
    (g : SimpleSection X L s I) (hd : ∀ x, X.π.rdim x = 1)
    {x : X.X} (hx : x ∈ I.support) : X.π.Chart x (fun _ : Unit => s x) := by
  obtain ⟨t,ht,_,he⟩ := (g.transv.sncAt x).exists_coord_range (e := id)
    Function.injective_id (by simpa using hx)
  simp only [iSup_const] at he
  apply Coord.chart _ (by simp [hd])
  apply ht.of_same_span _ _ (le_refl _)
  · rw [← he]
    rwa [← mem_support_iff_stalk_ne_top]
  · rw [← he, g.stalk, Set.range_const]

structure BranchData (X : SchFT k) where
  L : X.X.Line
  veryAmple : L.IsVeryAmple X.π
  s : X.X.Raw
  h₀ : X.X.Raw
  I : X.X.IdealSheafData
  J : X.X.IdealSheafData
  branch : SimpleSection X L s I
  auxiliary : SimpleSection X (L^2) h₀ J
  avoids : ∀ x ∈ I.support, IsUnit (h₀ x)

lemma BranchData.disjoint (b : BranchData X) :
    Disjoint (↑b.I.support : Set X.X) (↑b.J.support : Set X.X) :=
  Set.disjoint_left.mpr fun x hx => (b.auxiliary.unit x).mp (b.avoids x hx)

theorem branch_power [Infinite k] [Smooth X.π] [IsProper X.π]
    (hd : ∀ x, X.π.rdim x = 1) {A : X.X.Line} (hA : A.IsVeryAmple X.π)
    {B : Set X.ratPt} (hb : B.Finite) {n : ℕ} (hn : 2 * B.ncard < n) :
    ∃ b : BranchData X, b.L = A^n ∧ ∀ p ∈ B, p.val.support ∈ b.I.support := by
  obtain ⟨s,I,g,h,_⟩ := simple_through (X := X) hd hA hb Set.finite_empty
    (fun _ _ => Set.notMem_empty _) hn
  have hL := hA.pow (n := n) (by omega)
  have hI := support_finite (X := X) g.transv hd ()
  obtain ⟨t,J,u,_,ht⟩ := simple_through (X := X) hd hL Set.finite_empty hI
    (fun _ hp => hp.elim) (n := 2) (by simp)
  exact ⟨⟨A^n,hL,s,t,I,J,g,u,ht⟩,rfl,h⟩

theorem branch_high [Infinite k] [Smooth X.π] [IsProjective X.π]
    (hd : ∀ x, X.π.rdim x = 1) {B : Set X.ratPt} (hb : B.Finite) (N : ℕ) :
    ∃ (b : BranchData X) (A : X.X.Line) (n : ℕ), A.IsVeryAmple X.π ∧
      N ≤ n ∧ b.L = A^n ∧ ∀ p ∈ B, p.val.support ∈ b.I.support := by
  have := IsProjective.isProper X.π
  obtain ⟨A,hA⟩ := IsProjective.exists_isVeryAmple X.π
  obtain ⟨b,he,hb⟩ := branch_power (X := X) hd hA hb
    (n := 2 * B.ncard + N + 1) (by omega)
  exact ⟨b,A,_,hA,by omega,he,hb⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.SimpleSection.chart
#print axioms JSP1045.Prym.branch_high
