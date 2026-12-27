import OAI.NumberTheory.Transcendence.Geo.Log.SNCBundle
import OAI.NumberTheory.Transcendence.Geo.Proj.Twist

/-! Clearing a logarithmic pole in arbitrary dimension, by a diagonal
change of bases. Multiplication by a common multiple of the local
equations factors through the unfiltered module of regular forms. -/
noncomputable section
set_option maxHeartbeats 160000
namespace JSP1045.Prym.Graph
open Module Function OAI.NumberTheory.Transcendence Filter
open scoped nonZeroDivisors

theorem diagonal {R M N ι : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (a : Basis ι R M) (b : Basis ι R N)
    {σ : R →+* R} (hσ : σ = RingHom.id R) (f : M →ₛₗ[σ] N)
    (d : ι → R) (h : ∀ i, f (a i) = d i • b i) (hd : ∀ i, d i ∈ R⁰)
    (s : R) (hs : ∀ i, d i ∣ s) :
    Injective f ∧ ∀ v, ∃ u, f u = s • v := by
  subst σ
  constructor
  · have eq (i : ι) : (b.coord i).comp f = d i • a.coord i := by
      apply a.ext
      intro j
      classical
      simp only [LinearMap.comp_apply,h,map_smul,LinearMap.smul_apply,Basis.coord_apply,
        Basis.repr_self,Finsupp.single_apply]
      split
      · subst j; rfl
      · simp
    intro x y e
    apply a.repr.injective
    ext i
    have r := congrArg (b.coord i) e
    change (b.coord i).comp f x = (b.coord i).comp f y at r
    rw [eq] at r
    exact (mul_cancel_left_mem_nonZeroDivisors (hd i)).mp r
  · choose q hq using hs
    let g := b.constr R (fun i => q i • a i)
    have eq : f.comp g = s • LinearMap.id := by
      apply b.ext
      intro i
      change f (g (b i)) = s • b i
      rw [show g (b i) = _ from b.constr_basis R _ i,map_smul,h,← mul_smul,mul_comm,← hq]
    exact fun v => ⟨g v,congrArg (fun u : N →ₗ[R] N => u v) eq⟩

theorem untwist {T : Type} [TopologicalSpace T] {R : RingSh (TopSite T)}
    {M N : ModSh R} {L : LineBundle R} (f : ∀ x, M x → N x)
    (reg : ∀ x, ∀ m : M.Raw, M.TwRegAt L x m →
      N.TwRegAt L x (fun t => f t (m t)))
    (s : R.Raw) (hs : L.Reg s)
    (diag : ∀ x, Injective (f x) ∧ ∀ v, ∃ u, f x u = s x • v)
    (w : N.Raw) :
    ∃ m : M.Raw, (∀ x, f x (m x) = s x • w x) ∧
      ∀ x, N.RegAt x w → M.TwRegAt L x m := by
  choose m hm using fun x => (diag x).2 (w x)
  refine ⟨m,hm,fun x h => ?_⟩
  apply Sheets.regAt_reflect (b := (N.twist L).sheets) (f := f)
    (fun m hm => reg x m hm) (Eventually.of_forall fun t => (diag t).1)
  exact ((hs x).smul_twist h).congr (Eventually.of_forall fun t => (hm t).symm)

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.diagonal
#print axioms JSP1045.Prym.Graph.untwist
