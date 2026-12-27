import JSP1045.PrymDivSharp

/-! The marked anti-invariant factor and the Legendre factor span the
full endomorphism algebra jointly, even after restricting to vertical loops. -/
noncomputable section
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Scheme SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic Betti Matrix
open OAI.AlgebraicGeometry.ZilberPink Coefficients FlagGeneration.CurveDetection
open scoped Kronecker

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

lemma tensor_span_on {T : Hall} {B X : Type} [TopologicalSpace X]
    {x : T.Mark} {f : C(T.Pt,X)} (g : T.Pt → B)
    {V : ArithmeticSystem 2 T n} {W : ArithmeticSystem 2 T m}
    (hW : MonodromySpan f W x)
    (hV : ∀ t : Path (f (T.loc x)) (f (T.loc x)),
      Submodule.span ℂ {M | ∃ q : Path (T.loc x) (T.loc x), FixedBase g q ∧
        (q.map f.continuous).Homotopic t ∧ loopMatrix V x q = M} = ⊤) :
    Submodule.span ℂ (loopMatrix (V.tensor W) x '' {q | FixedBase g q}) = ⊤ := by
  obtain ⟨R,t,s⟩ := hW
  let U := Submodule.span ℂ (loopMatrix (V.tensor W) x '' {q | FixedBase g q})
  have top : Submodule.span ℂ (Set.range (id : Matrix n n ℂ → _)) = ⊤ := by
    rw [Set.range_id,Submodule.span_univ]
  apply kron_full top t
  intro A p
  change A ∈ U.comap ((kroneckerBilinear (R := ℂ)).flip (R p))
  refine ((hV p).ge.trans (Submodule.span_le.mpr ?_)) Submodule.mem_top
  rintro _ ⟨q,hq,k,rfl⟩
  change loopMatrix V x q ⊗ₖ R p ∈ U
  exact Submodule.subset_span ⟨q,hq,(loopMatrix_tensor (V := V) (W := W) x q).trans
    (congrArg (fun M => loopMatrix V x q ⊗ₖ M) (s q p k))⟩

lemma rich_on {T : Hall} {B : Type} {x : T.Mark} {V : ArithmeticSystem 2 T n} {g : T.Pt → B}
    (h : Submodule.span ℂ (loopMatrix V x '' {q | FixedBase g q}) = ⊤) : Rich V := by
  rw [rich_betti_iff V x]
  refine top_unique (h.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨q,_,rfl⟩
  exact ⟨.mk q,rfl⟩

namespace MarkedSmoothing
variable {K : Hall} {X : SNC K.A} {I : Type}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ} (Z : MarkedSmoothing X z N)

abbrev coupled (V : Coeff Z.C.star.U.H n) := (V.tensor (Z.ell.pull Z.leg)).plus

lemma coupled_good (V : Coeff Z.C.star.U.H n) (hv : V.Good) (hw : V.w = 1) :
    (Z.coupled V).Good ∧ (Z.coupled V).w = 0 := by
  refine ⟨(hv.tensor (Z.spec.good.pull Z.leg)).plus,?_⟩
  rw [coupled,Coeff.plus_w,Coeff.tensor_w,Coeff.pull_w,hw,Z.spec.weight]
  decide

variable [Connectivity] [StiffGeometry] (hd : ∀ x, X.U.π.rdim x = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))
    (V : Coeff Z.C.star.U.H n) (x : Z.C.star.U.H.Mark)
    (d : (n → ℚ) ≃ₗ[ℚ] Z.cov.anti (Z.C.star.U.H.loc x))
    (rep : ∀ (q : Path (Z.C.star.U.H.loc x) (Z.C.star.U.H.loc x)) y,
      Z.cov.stiff.tr ℚ 1 (.mk q) (d y).val = (d ((V.betti x x (.mk q)).val *ᵥ y)).val)

include hd pc d rep

theorem joint_span :
    Submodule.span ℂ (loopMatrix (Z.coupled V).toArithmeticSystem x ''
      {q | FixedBase Z.C.origin q}) = ⊤ := by
  exact tensor_span_on (V := V.toArithmeticSystem) Z.C.origin (Z.span x)
    (Z.anti_span hd pc _ d (fun q => (V.betti x x (.mk q)).val) rep)

theorem coupled_rich : Rich (Z.coupled V).toArithmeticSystem :=
  rich_on (Z.joint_span hd pc V x d rep)

end MarkedSmoothing
end JSP1045.Prym
#print axioms JSP1045.Prym.MarkedSmoothing.joint_span
#print axioms JSP1045.Prym.MarkedSmoothing.coupled_rich
