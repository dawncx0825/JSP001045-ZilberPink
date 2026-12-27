/-
SPDX-License-Identifier: Apache-2.0
The passage from a DeltaPool to a CurveInduction is adapted from OpenAI/math,
OpenAI and contributors, Jacobi/Deformation/Thickening.lean at
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Jacobi/Deformation/Thickening.lean
We retain the polynomial presentation of the entire chart, including the time-zero divisor.
-/
import JSP1045.PrymDivSlide

noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink AG Jacobi Transport Analytic
open MvPolynomial Function
variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {S : AffineChart E} {κ : Type} [Finite κ] (ι : Type) [Finite ι]

private lemma specialize {y : κ → S.A} (h : Charted E y)
    (f : MvPolynomial (κ ⊕ ι) E) (ne : f ≠ 0) :
    ∃ z : κ ⊕ ι → S.A, (∀ i, z (.inl i) = y i) ∧ aeval z f ≠ 0 := by
  obtain ⟨c,hc⟩ := not_forall.mp (mt MvPolynomial.funext ne)
  let w := Sum.elim (X (σ := κ) (R := E)) (fun i => C (c (.inr i)))
  let z := fun i => aeval y (w i)
  refine ⟨z,by simp [z,w],fun e => hc ?_⟩
  have q : aeval w f = 0 := h.injective (by rw [map_zero,comp_aeval_apply]; exact e)
  have v : (fun i => aeval (c ∘ Sum.inl) (w i)) = c := by
    funext i; cases i <;> simp [w]
  have m := congrArg (aeval (c ∘ Sum.inl)) q
  rw [comp_aeval_apply,v] at m
  simpa using m

private lemma poly_pool {y : κ → S.A} (h : Charted E y) :
    ∃ P : DeltaPool S (κ ⊕ ι), Surjective (aevalTower P.x (splice (P.ξ ∘ Sum.inr) P.t)) ∧ ∀ p q, P.Same p q →
      (∀ i, p (P.ξ (.inr i)) = q (P.ξ (.inr i))) → p = q := by
  obtain ⟨r,l⟩ := h.fork (fun i => X (R := E) (σ := Option (κ ⊕ ι)) (some (.inl i)))
  let z := r.a ∘ X
  refine ⟨⟨r.C,r.s,z none,z ∘ some,?_,?_⟩,?_,?_⟩
  · rw [show splice (z ∘ some) (z none) = z from funext (by rintro (_|_) <;> rfl)]
    exact (charted_X _).map r.a r.et
  · intro f ne
    obtain ⟨w,e,n⟩ := specialize ι h f ne
    obtain ⟨j,a,s⟩ := l (aeval (splice w 0)) (.id _ _) (by simp [splice,e])
    exact ⟨j,s,by simp [z,a,splice],by rw [comp_aeval_apply]; simpa [z,a,splice]⟩
  · let R := MvPolynomial (Option ι) S.A
    let f : S.A →ₐ[E] R := IsScalarTower.toAlgHom E S.A R
    let v := splice (Sum.elim (f ∘ y) (fun i : ι => (X (some i) : R))) (X none)
    obtain ⟨g,ga,gs⟩ := l (aeval v) f (fun i => by rw [aeval_X];rfl)
    let w := splice (z ∘ some ∘ Sum.inr) (z none)
    let e := aevalTower r.s w
    have ec (x : S.A) : e (g (r.s x)) = r.s x := by
      rw [gs]
      exact aevalTower_C ..
    have eq : e.comp g = AlgHom.id E r.C := by
      apply r.uniq _ _ _ ec
      suffices H : (e.comp g).comp r.a = (AlgHom.id E r.C).comp r.a from DFunLike.congr_fun H
      apply algHom_ext
      rintro (_ | (i | i))
      · change e (g (r.a (X none))) = _
        rw [ga,aeval_X]
        exact aevalTower_X ..
      · change e (g (r.a (X (some (Sum.inl i))))) = _
        rw [← r.eqn]
        exact (ec (y i)).trans (r.eqn i)
      · change e (g (r.a (X (some (Sum.inr i))))) = _
        rw [ga,aeval_X]
        exact aevalTower_X ..
    exact fun x => ⟨g x,DFunLike.congr_fun eq x⟩
  · intro p q k e
    refine r.uniq p q (DFunLike.congr_fun (show p.comp r.a = q.comp r.a from
      algHom_ext ?_)) k.base
    rintro (_|i)
    · exact k.time
    · cases i
      · rename_i i
        exact ((congrArg p (r.eqn i).symm).trans (k.base (y i))).trans (congrArg q (r.eqn i))
      · exact e _

def FreeBase.PolynomialBase {ι : Type} [Finite ι] (B : FreeBase S ι) : Prop :=
  Surjective (eval₂Hom B.x.ψ (splice B.k B.t))

theorem freeBase_poly {y : κ → S.A} (c : Charted E y) : ∃ B : FreeBase S ι, B.PolynomialBase := by
  obtain ⟨P,hp,u⟩ := poly_pool ι c
  let Z := (S.Pt × ℂ) × (ι → ℂ)
  have : _root_.AlgebraicGeometry.Smooth (model Z).π :=
    smooth_prod (smooth_prod inferInstance smooth_complex) (smooth_pi fun _ => smooth_complex)
  have dim (p : Z) : HasDim p (Nat.card (Option (κ ⊕ ι))) := by
    let := Fintype.ofFinite ι
    let := Fintype.ofFinite κ
    simpa [Nat.card_eq_fintype_card,add_right_comm _ 1] using
      ((c.dim p.1.1).prod (pureDim_model ℂ p.1.2)).prod (pureDim_model (ι → ℂ) p.2)
  let X := Sol (algebraMap E ℂ) P.A
  let k : ι → P.A := P.ξ ∘ Sum.inr
  let f : X → Z := fun p => ((p.comp P.x,p P.t),p ∘ k)
  have m (T : Type) [Var T] (p : T → X)
      (a : ∀ r, Morph (fun t => p t r)) : Morph (f ∘ p) :=
    ((into_hall S.H (fun _ => a _)).prodMk (a _)).prodMk
      (morph_pi_iff.mpr fun _ => a _)
  have i : Set.InjOn f {p | p P.t ≠ 0} := by
    intro p hp q _ e
    obtain ⟨⟨x,t⟩,v⟩ := (Prod.mk.inj e).imp Prod.mk.inj id
    exact Sol.equivAlgHom.injective (u _ _ ⟨DFunLike.congr_fun x,t,hp⟩ (congrFun v))
  obtain ⟨j,_⟩ := P.reach 1 one_ne_zero
  have conn := P.chart.connect none (S.a.comp j) dim f m i
  have := P.chart.smooth
  let Y := house P.A conn
  have ne : P.t ≠ 0 := by
    obtain ⟨p,hp⟩ := (P.chart.dense none).nonempty
    exact fun h => hp ((congrArg p h).trans (map_zero p))
  obtain ⟨a⟩ := AffineChart.away (X := Y) ne
  refine ⟨⟨⟨Y,AffineChart.hom P.x,_,P.ξ,P.t,P.chart,?_,a⟩,k,i,dim⟩,hp⟩
  intro g ng
  obtain ⟨d,x,t,n⟩ := P.reach g ng
  exact ⟨AffineChart.hom d, Hom.ext (RingHom.ext x),t,n⟩


end JSP1045.Prym
#print axioms JSP1045.Prym.freeBase_poly
