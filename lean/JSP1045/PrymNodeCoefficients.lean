import JSP1045.PrymNodeFiber

/-! All four polynomials use a single finite list of coefficients
algebraic over the original parameter ring. -/
noncomputable section
set_option maxHeartbeats 245000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory Limits Scheme Set SFT
open OAI.NumberTheory.Transcendence

variable {R A k ι : Type} [CommRing R] [CommRing A] [Field k] [IsAlgClosed k]
    {X : SchFT R} {Y : SchFT k} {Z : SchFT A} {W : SchFT ℂ}
    {i : R →+* k} {j : R →+* A} {u : k →+* ℂ} {v : A →+* ℂ}
    {D : Embedding X ι}

private lemma compare (a : Cart (Sp.map i) Y X) (b : Cart (Sp.map j) Z X)
    (q : Cart (Sp.map v) W Z) (e : u.comp i = v.comp j)
    {P c d : MvPolynomial ι k} {P' c' d' : MvPolynomial ι A} {E : Set X.X}
    (ep : MvPolynomial.map u P = MvPolynomial.map v P')
    (ec : MvPolynomial.map u c = MvPolynomial.map v c')
    (ed : MvPolynomial.map u d = MvPolynomial.map v d')
    {L : Y.X.Line} (hr : L.Reg ((D.pull a).eval P))
    (hf : {x | ¬ IsUnit ((D.pull a).eval P x)}.Finite)
    (H : Separates Y ((D.pull a).eval P) ((D.pull a).eval c) ((D.pull a).eval d)
      (a.hom ⁻¹' E)) :
    Separates W (q.hom.rawMap ((D.pull b).eval P')) (q.hom.rawMap ((D.pull b).eval c'))
      (q.hom.rawMap ((D.pull b).eval d')) (q.hom ⁻¹' (b.hom ⁻¹' E)) := by
  obtain ⟨r,hr'⟩ := Embedding.bridge a b q e
  have hs := H.pull hr hf r
  have he : r.hom ⁻¹' (a.hom ⁻¹' E) = q.hom ⁻¹' (b.hom ⁻¹' E) := by
    change (r.hom ≫ a.hom) ⁻¹' E = (q.hom ≫ b.hom) ⁻¹' E
    rw [hr']
  rw [← Embedding.pull_eval,← Embedding.pull_eval,← Embedding.pull_eval,
    D.pull_twice a b r q hr',ep,ec,ed,he] at hs
  rwa [← Embedding.pull_eval,← Embedding.pull_eval,← Embedding.pull_eval]

variable [IsDomain R] {f : R →+* ℂ} [Finite ι] {J : Type} [Finite J]

theorem coefficients (Q : SNC R) (z : J → (base (Sp R) ⟶ Q.U))
    (D : Embedding Q.bar ι) (hd : ∀ x, Q.U.π.rdim x = 1)
    (inj : Function.Injective f) (N : ℕ) :
    ∃ F : Set ℂ, F.Finite ∧ (letI := f.toAlgebra; ∀ a ∈ F, IsAlgebraic R a) ∧
      ∀ (A : Type) (_ : CommRing A) (j : R →+* A) (v : A →+* ℂ),
      v.comp j = f → Function.Injective v → F ⊆ range v →
      let Y := Q.baseChange (Sp.map j)
      let E := D.pull (Q.bar.cart (Sp.map j))
      let r := Y.bar.cart (Sp.map v)
      ∃ (n : ℕ) (P H c d : MvPolynomial ι A), N ≤ n ∧ 0 < n ∧
        P.IsHomogeneous n ∧ H.IsHomogeneous (n*2) ∧ c.IsHomogeneous n ∧ d.IsHomogeneous n ∧
        (E.pull r).success n (MvPolynomial.map v P) (MvPolynomial.map v H)
          (r.hom ⁻¹' targets Y (liftMarks Q z (Sp.map j))) ∧
        (∀ x ∈ (range Y.j.hom)ᶜ, ¬ IsUnit (E.eval c x)) ∧
        (∀ x ∈ (range Y.j.hom)ᶜ, ¬ IsUnit (E.eval d x)) ∧
        FiberSep Y.bar (Sp.pt v) (E.eval P) (E.eval c) (E.eval d) (range Y.j.hom)ᶜ := by
  obtain ⟨k,_,i,u,_,e,alg⟩ := geometric_field inj
  let Y := Q.baseChange (Sp.map i)
  let a := Q.bar.cart (Sp.map i)
  have dim : ∀ x, Y.U.π.rdim x = 1 := fun x =>
    (Hom.rdim_baseChange (Q.U.cart (Sp.map i)).pb x).trans (hd _)
  obtain ⟨n,P,H,c,d,hn,hp,hP,hH,hc,hD,h,sep⟩ :=
    sections Y (liftMarks Q z (Sp.map i)) (D.pull a) dim N
  let U (p : MvPolynomial ι k) : Set ℂ := (MvPolynomial.map u p).coeffs
  have hu (p) : U p ⊆ range u := MvPolynomial.mem_range_map_iff_coeffs_subset.mp ⟨p,rfl⟩
  have hf (p) : (U p).Finite := Finset.finite_toSet _
  refine ⟨(U P ∪ U H) ∪ (U c ∪ U d),((hf P).union (hf H)).union ((hf c).union (hf d)),?_,?_⟩
  · intro x hx
    obtain ⟨b,rfl⟩ := union_subset (union_subset (hu P) (hu H)) (union_subset (hu c) (hu d)) hx
    exact alg b
  intro A _ j v hj hv sub
  obtain ⟨⟨sP,sH⟩,sc,sd⟩ := (show (U P ⊆ range v ∧ U H ⊆ range v) ∧
    U c ⊆ range v ∧ U d ⊆ range v by simpa only [union_subset_iff] using sub)
  obtain ⟨P',hP',ep⟩ := Embedding.polynomial_lift hP hv sP
  obtain ⟨H',hH',eh⟩ := Embedding.polynomial_lift hH hv sH
  obtain ⟨c',hc',ec⟩ := Embedding.polynomial_lift hc hv sc
  obtain ⟨d',hd',ed⟩ := Embedding.polynomial_lift hD hv sd
  let Z := Q.baseChange (Sp.map j)
  let b := Q.bar.cart (Sp.map j)
  let q := Z.bar.cart (Sp.map v)
  have hf' := finite_support (X := Y.bar) h.1 (compact_rdim Y dim)
  have ee : (range Y.j.hom)ᶜ = a.hom ⁻¹' (range Q.j.hom)ᶜ :=
    congrArg compl (SnPair.range_pullback (Q.cart (Sp.map i)).comm.pb)
  have ee' : (range Z.j.hom)ᶜ = b.hom ⁻¹' (range Q.j.hom)ᶜ :=
    congrArg compl (SnPair.range_pullback (Q.cart (Sp.map j)).comm.pb)
  rw [ee] at sep
  have t := compare (D := D) a b q (e.trans hj.symm) ep ec ed h.1.sr hf' sep
  rw [← ee'] at t
  refine ⟨n,P',H',c',d',hn,hp,hP',hH',hc',hd',?_,
    boundary_down Z ((D.pull b).reg hc') hv t.van_c,
    boundary_down Z ((D.pull b).reg hd') hv t.van_d,fiber_down q t⟩
  dsimp only [Y] at h
  rw [targets_baseChange] at h
  dsimp only
  rw [targets_baseChange]
  exact D.compare a b q (e.trans hj.symm) ep eh h

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.coefficients
