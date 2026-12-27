import JSP1045.PinkThetaPhase
noncomputable section
namespace JSP1045.Jacobi
open Matrix OAI.NumberTheory.Transcendence Exponential.Siegel
open scoped Matrix.Norms.Elementwise
variable {g N : ℕ} {τ : Mat g} {P : Gamma g}

theorem shift_zero (h : IsSiegel τ) (v : Vect g) (w : Vect g) :
    thetaF v τ w = expi (signQ v) * expi (pairing w v) * thetaF 0 τ (w+v) := by
  simpa only [zero_add,sndV_zero,add_zero,signQ,pairing] using thetaF_shift h.1 0 v w

theorem Principal.law (p : Principal N P) (h : IsSiegel τ) (z : V g) (m : Idx g → ℤ) :
    expi (signQ (iv ℂ m)) * expi (pairing (edge z) (iv ℂ m)) *
      (expi (thetaQuad (P.act τ) (edge z + iv ℂ m)) *
        pull τ P (W (P.act τ) *ᵥ (edge z + iv ℂ m))) = pull τ P z := by
  have l : Level N (iv ℂ m) := level_iv _
  obtain ⟨v,a,b⟩ := p.moves l
  have e := shift_zero h (P.mx ℂ *ᵥ iv ℂ m) (P.mx ℂ *ᵥ edge z)
  rw [pairing,Gamma.pair_mx,← mulVec_add,gauge h P,b,a.sign l,a.char l] at e
  have t := thetaF_shift_int τ 0 (P.mx ℂ *ᵥ edge z) m
  rw [zero_add,fstV_zero,zero_dotProduct,expi,mul_zero,Complex.exp_zero,one_mul] at t
  exact e.symm.trans t

theorem Principal.pull_law (p : Principal N P) (h : IsSiegel τ) : Law (P.act τ) (pull τ P) := by
  refine ⟨pull_smooth h P,fun z v => ?_,fun z n => ?_⟩
  · have a := p.law h z (Sum.elim 0 v)
    simpa [iv_elim,edge,signQ,pairing,pair_blocks,thetaQuad,fstV_add,sndV_add,W_mulVec,expi] using a
  · have a := p.law h z (Sum.elim n 0)
    simp only [iv_elim,iv_zero,edge,signQ,pairing,pair_blocks,thetaQuad,fstV_add,fstV_elim,
      sndV_elim,mulVec_add,W_mulVec,mulVec_zero,zero_add,add_zero,dotProduct_zero,
      sub_zero,expi,mul_zero,Complex.exp_zero,one_mul,← mul_assoc,← Complex.exp_add] at a
    refine Eq.trans ?_ a
    congr 2
    simp only [θexp,dotProduct_add,dotProduct_comm z]
    congr 1
    ring

theorem Principal.trivial (N g : ℕ) : Principal N (1 : Gamma g) :=
  ⟨0,by simp⟩

theorem Principal.zero_formula (p : Principal N P) (h : IsSiegel τ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ w, thetaF 0 τ (P.mx ℂ *ᵥ w) = c * thetaF 0 (P.act τ) w := by
  have q := (Principal.trivial N g).pull_law (P.siegel h)
  rw [Gamma.one_act] at q
  obtain ⟨c,hc,e⟩ := (p.pull_law h).proportional q (pull_nonzero h P)
    (pull_nonzero (P.siegel h) 1)
  refine ⟨c,hc,fun w => ?_⟩
  have a := gauge (P.siegel h) 1 w
  rw [Gamma.one_act,Gamma.one_mx,one_mulVec] at a
  rw [gauge h P,e,a,mul_left_comm]

theorem Principal.formula (p : Principal N P) (h : IsSiegel τ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ u : Vect g, Level N u → ∀ w,
      thetaF u τ (P.mx ℂ *ᵥ w) = c * thetaF u (P.act τ) w := by
  obtain ⟨c,hc,e⟩ := p.zero_formula h
  refine ⟨c,hc,fun u l w => ?_⟩
  obtain ⟨v,a,b⟩ := p.moves l
  have eq := shift_zero h (P.mx ℂ *ᵥ u) (P.mx ℂ *ᵥ w)
  rw [pairing,Gamma.pair_mx,← mulVec_add,e,b,a.sign l,a.char l] at eq
  rw [eq,shift_zero (P.siegel h) u w,pairing,mul_left_comm]

end JSP1045.Jacobi
#print axioms JSP1045.Jacobi.Principal.formula
