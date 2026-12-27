import JSP1045.PrymDivPair

/-! On a smooth compactified curve, choose a transverse section
containing the entire boundary and all the given interior marks.
The second section avoids the *whole* zero divisor of the first. -/
noncomputable section
set_option maxHeartbeats 48000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence

variable {k : Type} [Field k] {X : SchFT k} {ι : Type}

lemma split_finite_closed [IsAlgClosed k] {D : Set X.X} (hd : D.Finite)
    (hc : IsClosed D) (x : X.X) (hx : x ∈ D) : ∃ p : X.ratPt, p.val.support = x := by
  let B := (fun p : X.ratPt => p.val.support) ⁻¹' D
  have hf : B.Finite := hd.preimage X.support_injective.injOn
  let := hf.fintype
  let A : Set X.X := ⋃ p : B, {p.val.val.support}
  have ca : IsClosed A := isClosed_iUnion_of_finite fun p => SFT.ratPt_closed p.val
  suffices x ∈ A by
    obtain ⟨p,hp⟩ := mem_iUnion.mp this
    exact ⟨p.val, (mem_singleton_iff.mp hp).symm⟩
  by_contra hn
  obtain ⟨p,hp⟩ := SFT.exists_ratPt_mem (X := X) (Z := D ∩ Aᶜ)
    ⟨x,hx,hn⟩ (hc.isLocallyClosed.inter ca.isOpen_compl.isLocallyClosed)
  exact hp.2 (mem_iUnion.mpr ⟨⟨p,hp.1⟩,rfl⟩)

variable (P : SNC k) (z : ι → P.U.ratPt)

/-- A marked simple divisor, with any extra simple zeros left unlabelled. -/
structure MarkedBranch extends BranchData P.bar where
  boundary : (range P.j.hom)ᶜ ⊆ (↑I.support : Set P.bar.X)
  marks (i : ι) : P.j.hom (z i).val.support ∈ I.support

lemma marked_branch_split [Infinite k] [Finite ι] (hd : ∀ x, P.U.π.rdim x = 1)
    (split : ∀ x ∉ range P.j.hom, ∃ p : P.bar.ratPt, p.val.support = x) (N : ℕ) :
    ∃ (b : MarkedBranch P z) (A : P.bar.X.Line) (n : ℕ),
      A.IsVeryAmple P.bar.π ∧ N ≤ n ∧ b.L = A^n := by
  let B := (fun p : P.bar.ratPt => p.val.support) ⁻¹' (range P.j.hom)ᶜ
  have hf : B.Finite := (boundary_finite P hd).preimage P.bar.support_injective.injOn
  obtain ⟨b,A,n,hA,hn,he,hb⟩ := branch_high (X := P.bar) (compact_rdim P hd)
    (hf.union (finite_range fun i => P.j.pt (z i))) N
  refine ⟨⟨b,?_,?_⟩,A,n,hA,hn,he⟩
  · intro x hx
    obtain ⟨p,rfl⟩ := split x hx
    exact hb p (Or.inl hx)
  · intro i
    have hi := hb _ (Or.inr ⟨i,rfl⟩)
    change (P.j.hom.pt (z i).val).support ∈ b.I.support at hi
    simpa using hi

theorem marked_branch [IsAlgClosed k] [Finite ι] (hd : ∀ x, P.U.π.rdim x = 1) (N : ℕ) :
    ∃ (b : MarkedBranch P z) (A : P.bar.X.Line) (n : ℕ),
      A.IsVeryAmple P.bar.π ∧ N ≤ n ∧ b.L = A^n :=
  marked_branch_split P z hd (split_finite_closed (X := P.bar) (boundary_finite P hd)
    P.j.hom.isOpenEmbedding.isOpen_range.isClosed_compl) N

end JSP1045.Prym
#print axioms JSP1045.Prym.marked_branch
