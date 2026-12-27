import JSP1045.PrymVanScale
import JSP1045.PrymAnchor

/-! The varying H¹ quotient of an actual pencil gives a rich tensor
factor. The independent auxiliary factor can still be witnessed by
its own collection of vanishing cycles. -/
noncomputable section
namespace JSP1045.Prym.Vanishing
open OAI.NumberTheory.Transcendence MumfordTate.M PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection
open Set Function Filter Topology Betti Pencil Milnor Curves Plane VanPacket Module Matrix
open scoped Kronecker

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {F : VanPacket X (B × ℂ)} {s : B} {N : Set (F.PB s)} {a : F.good}
    {Y P : Type} [TopologicalSpace Y] [TopologicalSpace P] {G : VanPacket Y P}
    {D : Deck F}
    {n r : Type} [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r] [Nonempty n]

local notation "η" => algebraMap ℚ ℂ

theorem PencilH1.span (p : PencilH1 F s N) (R : Rescale D G s) (hd : D.Ambient)
    (b : kernel F a ≃ₗ[ℚ] Dual ℚ (kernel F a))
    (pair : ∀ (q : πpath a a) x y, b (action q x) (action q y) = b x y)
    (e : kernel F a ≃ₗ[ℚ] (n → ℚ)) (A : πpath a a → Matrix n n ℚ)
    (rep : ∀ q v, A q *ᵥ e v = e (action q v)) :
    Submodule.span ℂ (range (fun q => (A q).map η)) = ⊤ := by
  have : Nontrivial (kernel F a) := e.symm.injective.nontrivial
  refine sharp_span (p.sharp (R.live p hd a) a) ?_ b pair e rep ?_ _
    (fun q => Submodule.subset_span (mem_range_self q))
  · intro g h
    exact ⟨h.trans g.symm,fun c => Subtype.ext (by simp)⟩
  · intro g h
    refine ⟨h.trans g,ext_of_mulVec_single (fun i => ?_)⟩
    obtain ⟨v,hv⟩ := e.surjective (Pi.single i 1)
    rw [← hv,← mulVec_mulVec,rep,rep,rep,action_trans]

variable {H : Hall}

theorem PencilH1.tensor_rich (p : PencilH1 F s N) (R : Rescale D G s) (hd : D.Ambient)
    (b : kernel F a ≃ₗ[ℚ] Dual ℚ (kernel F a))
    (pair : ∀ (q : πpath a a) x y, b (action q x) (action q y) = b x y)
    (e : kernel F a ≃ₗ[ℚ] (n → ℚ)) (A : πpath a a → Matrix n n ℚ)
    (rep : ∀ q v, A q *ᵥ e v = e (action q v))
    (V : ArithmeticSystem 2 H (n × r)) (x : H.Mark) (E : Cycles r)
    (left : ∀ j, (A j).map η ⊗ₖ (1 : Matrix r r ℂ) ∈ matrices V x)
    (right : ∀ j, (1 : Matrix n n ℂ) ⊗ₖ E.T j ∈ matrices V x) :
    Rich V := by
  let S := {M : Matrix r r ℂ | (1 : Matrix n n ℂ) ⊗ₖ M ∈ matrices V x}
  have g : Submodule.span ℂ S = ⊤ := by
    apply E.span_top _ _ right
    · change (1 : Matrix n n ℂ) ⊗ₖ (1 : Matrix r r ℂ) ∈ matrices V x
      rw [one_kronecker_one]
      exact id_mem V x
    · intro A a B b
      simp only [S,Set.mem_ofPred_eq] at a b ⊢
      simpa only [← mul_kronecker_mul,one_mul] using mul_mem a b
  rw [rich_betti_iff V x]
  rw [← Subtype.range_coe (s := S)] at g
  apply kron_full (p.span R hd b pair e A rep) g
  rintro q ⟨M,hM⟩
  apply Submodule.subset_span
  change (1 : Matrix n n ℂ) ⊗ₖ M ∈ matrices V x at hM
  change (A q).map η ⊗ₖ M ∈ matrices V x
  simpa only [← mul_kronecker_mul,one_mul,mul_one] using mul_mem (left q) hM

end JSP1045.Prym.Vanishing
#print axioms JSP1045.Prym.Vanishing.PencilH1.tensor_rich
