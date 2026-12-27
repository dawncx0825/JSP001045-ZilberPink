import JSP1045.PrymNodeDirections
import JSP1045.PrymDiscrete

/-! Choose a transverse section through the marks and the boundary,
and directions moving all of its interior zeros. The directions need
not vanish at the marks. -/
noncomputable section
set_option maxHeartbeats 105000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory Set Scheme IdealSheafData SFT
open OAI.NumberTheory.Transcendence

variable {k ι : Type} [Field k] {X : SchFT k}

lemma finite_support [Smooth X.π] [IsProper X.π]
    {L : X.X.Line} {s h : X.X.Raw} (H : Transverse X.π L s h)
    (hd : ∀ x, X.π.rdim x = 1) :
    {x | ¬ IsUnit (s x)}.Finite := by
  obtain ⟨I,e⟩ := exists_ideal_line H.sr
  have := H.zero_etale hd I e
  let f := I.subschemeι ≫ X.π
  have : LocallyQuasiFinite f := by
    constructor
    intro U hU V hV hVU
    let := (f.appLE U V hVU).hom.toAlgebra
    have := (Etale.etale_appLE (f := f) hU hV hVU).toAlgebra
    exact inferInstanceAs (Algebra.QuasiFinite Γ(Sp k, U) Γ(I.subscheme, V))
  have := IsFinite.of_isProper_of_locallyQuasiFinite f
  have := Scheme.Hom.finite_of_isFinite_field f
  refine (finite_range I.subschemeι).subset ?_
  rw [I.range_subschemeι]
  intro x hx
  rw [SetLike.mem_coe,mem_support_iff_stalk_ne_top,e,Ne,Ideal.span_singleton_eq_top]
  exact hx

def interiorZeros (X : SchFT k) (s : X.X.Raw) (B : Set X.X) : Set X.ratPt :=
  {p | p.val.support ∉ B ∧ ¬ IsUnit (s p.val.support)}

structure Separates (X : SchFT k) (s c d : X.X.Raw) (B : Set X.X) : Prop where
  van_c (x) : x ∈ B → ¬ IsUnit (c x)
  van_d (x) : x ∈ B → ¬ IsUnit (d x)
  den (p) : p ∈ interiorZeros X s B → p.val.eval d ≠ 0
  sep (p) : p ∈ interiorZeros X s B → ∀ q ∈ interiorZeros X s B, p ≠ q →
    p.val.eval c * q.val.eval d - p.val.eval d * q.val.eval c ≠ 0

variable [IsAlgClosed k] [Finite ι] {J : Type} [Finite J]

theorem choose_directions (Y : SNC k) (D : Embedding Y.bar ι)
    (dim : ∀ x, Y.U.π.rdim x = 1) {n : ℕ} {s h : Y.bar.X.Raw}
    (H : Transverse Y.bar.π (D.L^n) s h)
    (hn : 2 * (((range Y.j.hom)ᶜ : Set Y.bar.X).ncard + 1) < n) :
    ∃ c d : MvPolynomial ι k, c.IsHomogeneous n ∧ d.IsHomogeneous n ∧
      Separates Y.bar s (D.eval c) (D.eval d) (range Y.j.hom)ᶜ := by
  let B := (range Y.j.hom)ᶜ
  let M := (fun p : Y.bar.ratPt => p.val.support) ⁻¹' B
  have hb : B.Finite := boundary_finite Y dim
  have hm : M.Finite := hb.preimage Y.bar.support_injective.injOn
  have le : M.ncard ≤ B.ncard := ncard_le_ncard_of_injOn (fun p => p.val.support)
    (fun _ h => h) Y.bar.support_injective.injOn hb
  have hf : (interiorZeros Y.bar s B).Finite :=
    ((finite_support (X := Y.bar) H (compact_rdim Y dim)).preimage
      Y.bar.support_injective.injOn).subset fun _ h => h.2
  obtain ⟨w⟩ := directions D (compact_rdim Y dim) hm hf (fun _ h t => t.1 h)
    (n := n) (by change 2 * (B.ncard + 1) < n at hn; omega)
  have van (a : Y.bar.X.Raw) (e : ∀ p ∈ M, p.val.eval a = 0) (x) (hx : x ∈ B) :
      ¬ IsUnit (a x) := by
    obtain ⟨p,rfl⟩ := split_finite_closed (X := Y.bar) hb
      Y.j.hom.isOpenEmbedding.isOpen_range.isClosed_compl x hx
    exact fun u => (unit_eval p _).mp u (e p hx)
  exact ⟨w.c,w.d,w.hc,w.hd,van _ w.van_c,van _ w.van_d,w.den,w.sep⟩

theorem sections (Y : SNC k) (z : J → (base (Sp k) ⟶ Y.U)) (D : Embedding Y.bar ι)
    (dim : ∀ x, Y.U.π.rdim x = 1) (N : ℕ) :
    ∃ (n : ℕ) (P Q c d : MvPolynomial ι k), N ≤ n ∧ 0 < n ∧
      P.IsHomogeneous n ∧ Q.IsHomogeneous (n*2) ∧ c.IsHomogeneous n ∧ d.IsHomogeneous n ∧
      D.success n P Q (targets Y z) ∧
      Separates Y.bar (D.eval P) (D.eval c) (D.eval d) (range Y.j.hom)ᶜ := by
  obtain ⟨n,P,Q,le,pos,hp,hq,s⟩ := Embedding.generic Y z D dim
    (N + 2 * (((range Y.j.hom)ᶜ : Set Y.bar.X).ncard + 1) + 1)
  obtain ⟨c,d,hc,hd,t⟩ := choose_directions Y D dim s.1 (by omega)
  exact ⟨n,P,Q,c,d,by omega,pos,hp,hq,hc,hd,s,t⟩

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.sections
