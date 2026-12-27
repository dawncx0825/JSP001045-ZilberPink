import JSP1045.PrymNodeCoefficients

/-! On one dense, generically finite base change we have a marked
polynomial and both moving directions. The directions vanish on the
whole relative boundary and separate all interior zeros in the chosen
complex fiber. -/
noncomputable section
set_option maxHeartbeats 450000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory Function Set SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open HallTile BettiFrame.Family

variable {R : Type} [CommRing R] {I : Type}

structure Moving (X : SNC R) (z : I → (base (Sp R) ⟶ X.U)) (N : ℕ)
    (b : (Sp R).pt ℂ) where
  m : MarkedPolynomial X z N
  c : MvPolynomial m.ι R
  d : MvPolynomial m.ι R
  hc : c.IsHomogeneous m.n
  hd : d.IsHomogeneous m.n
  bc : ∀ x ∉ range X.j.hom, ¬ IsUnit (m.D.eval c x)
  bd : ∀ x ∉ range X.j.hom, ¬ IsUnit (m.D.eval d x)
  sep : FiberSep X.bar b m.s (m.D.eval c) (m.D.eval d) (range X.j.hom)ᶜ

variable {K : Hall} [Finite I]

theorem hall_moving (X : SNC K.A) (z : I → (base (Sp K.A) ⟶ X.U))
    (inj : Injective K.a.toRingHom) (dim : ∀ x, X.U.π.rdim x = 1) (N : ℕ) :
    ∃ (B : Hall) (g : Pass B K) (Z : SNC B.A) (w : I → (base (Sp B.A) ⟶ Z.U))
      (a : SnPair.Cart (Sp.map g.ψ) Z X), DenseFinite g ∧
      g.lift B.zero = K.zero ∧ Injective B.a.toRingHom ∧
      (∀ i, (Cart.base _).Comm a.U (w i) (z i)) ∧ Nonempty (Moving Z w N (Sp.pt B.a.toRingHom)) := by
  let := GeometricPeriods.Tin.of_prerequisites
  obtain ⟨ι,fi,⟨D⟩⟩ := Embedding.exists_finite X.bar
  obtain ⟨F,hF,alg,coeff⟩ := coefficients X z D dim inj N
  obtain ⟨J,e,de,le,ij,sub⟩ := adjoin_coefficients inj F hF alg
  have hj : J.a.toRingHom.comp e.ψ = K.a.toRingHom :=
    RingHom.ext (pointed_comm (u := e) le)
  obtain ⟨n,P,Q,c,d,hn,np,hP,hQ,hc,hd,H,bc,bd,sep⟩ := coeff J.A _ e.ψ J.a.toRingHom hj ij sub
  let v := Sp.map e.ψ
  let Y := X.baseChange v
  let t := liftMarks X z v
  let E : Embedding Y.bar ι := D.pull (X.bar.cart v)
  obtain ⟨b,hb,ok⟩ := Embedding.shrink Y t E ij np hP hQ H
  have nb : J.loc J.zero b ≠ 0 := by rw [J.loc_zero];exact hb
  obtain ⟨B,u,p,lu⟩ := Pass.inlet_mark J.zero b nb
  let r := Sp.map u.ψ
  let Z := Y.baseChange r
  let w := liftMarks Y t r
  have ec : r ≫ v = Sp.map (e.comp u).ψ := (Sp.map_comp ..).symm
  let a := ((Y.cart r).comp (X.cart v)).cast ec
  have ib := principal_generic (e := u) ⟨_,p⟩ lu (by rw [J.loc_zero];exact ij)
  refine ⟨B,e.comp u,Z,w,a,de.comp (DenseFinite.principal ⟨_,p⟩),?_,ib,?_,?_⟩
  · change e.lift (u.lift B.zero) = K.zero
    rw [lu,le]
  · intro i
    have ht : (Cart.base v).Comm (X.cart v).U (t i) (z i) :=
      Cart.comm_liftMap (Cart.base v) (X.cart v).U _
    have hw : (Cart.base r).Comm (Y.cart r).U (w i) (t i) :=
      Cart.comm_liftMap (Cart.base r) (Y.cart r).U _
    exact comm_chain ec hw ht

  · let m : MarkedPolynomial Z w N :=
      ⟨ι,E.pull (Y.bar.cart r),n,hn,np,_,_,hP.map u.ψ,hQ.map u.ψ,ok B.A _ u.ψ p.unit⟩
    have ep : r.pt (Sp.pt B.a.toRingHom) = Sp.pt J.a.toRingHom := by
      rw [Sp.map_pt,Sp.toRingHom_pt]
      exact congrArg Sp.pt (RingHom.ext (pointed_comm (u := u) lu))
    have eq : (range Z.j.hom)ᶜ = (Y.bar.cart r).hom ⁻¹' (range Y.j.hom)ᶜ :=
      congrArg compl (SnPair.range_pullback (Y.cart r).comm.pb)
    refine ⟨⟨m,MvPolynomial.map u.ψ c,MvPolynomial.map u.ψ d,hc.map u.ψ,hd.map u.ψ,?_,?_,?_⟩⟩
    · intro x hx
      change ¬ IsUnit ((E.pull (Y.bar.cart r)).eval (MvPolynomial.map u.ψ c) x)
      rw [E.pull_eval,Scheme.Hom.isUnit_rawMap]
      exact bc _ (show x ∈ (Y.bar.cart r).hom ⁻¹' (range Y.j.hom)ᶜ from eq ▸
        (show x ∈ (range Z.j.hom)ᶜ from hx))
    · intro x hx
      change ¬ IsUnit ((E.pull (Y.bar.cart r)).eval (MvPolynomial.map u.ψ d) x)
      rw [E.pull_eval,Scheme.Hom.isUnit_rawMap]
      exact bd _ (show x ∈ (Y.bar.cart r).hom ⁻¹' (range Y.j.hom)ᶜ from eq ▸
        (show x ∈ (range Z.j.hom)ᶜ from hx))
    · dsimp only [m,MarkedPolynomial.s]
      rw [E.pull_eval,E.pull_eval,E.pull_eval,eq]
      exact sep.pull (Y.bar.cart r) ep

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.hall_moving
