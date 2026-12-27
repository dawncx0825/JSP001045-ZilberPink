import JSP1045.PrymPureKernel
import JSP1045.PrymModerate
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMapsResults

/-! Restrict the period panel to the minus summand in integral
Betti coordinates. -/
noncomputable section
namespace JSP1045.Prym.Pure
open Matrix Module Function
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Coefficients
variable {n : Type} [Fintype n] [DecidableEq n]

lemma free_matrix {R : Type} [CommRing R] {V : Type} [AddCommGroup V] [Module R V]
    {T : V →ₗ[R] V} {b : Basis n R V} {τ : Matrix n n R}
    (ht : Expresses τ (T ∘ b) b) [Module.Free R (LinearMap.ker (T + LinearMap.id))] :
    Module.Free R (τ + 1).mulVecLin.ker := by
  let a := Fintype.linearCombination R b
  have ha := b.formsBasis.bijective_linearCombination
  let e := LinearEquiv.ofBijective a ha
  have mem (v) : a v ∈ LinearMap.ker (T + LinearMap.id) ↔ v ∈ (τ + 1).mulVecLin.ker := by
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    change T (a v) + a v = 0 ↔ (τ + 1) *ᵥ v = 0
    have r : T (a v) = a (τ *ᵥ v) := by
      simpa only [a,Fintype.linearCombination_apply,map_sum,map_smul,Function.comp_apply]
        using ht.mulVec v
    rw [add_mulVec,one_mulVec,r,← map_add]
    exact ⟨fun h => ha.injective (h.trans (map_zero a).symm),fun h => by rw [h,map_zero]⟩
  refine Module.Free.of_equiv (e.ofSubmodules _ (LinearMap.ker (T + LinearMap.id)) ?_).symm
  ext y
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (mem v).mpr hv
  · intro hy
    obtain ⟨v,rfl⟩ := ha.surjective y
    exact ⟨v,(mem v).mp hy,rfl⟩

variable {H : Hall} {X : Panel 2 H n}

theorem anti_panel {V : Type} [AddCommGroup V] [Module H.A V]
    {T : V →ₗ[H.A] V} {b : Basis n H.A V} (τ : X.Map X)
    (ht : Expresses τ.dR (T ∘ b) b) [Module.Free H.A (LinearMap.ker (T + LinearMap.id))]
    (s : X.Sound) (i : X.Integral) (b₀ : X.BettiIntegral) (g : Moderate X.P) :
    ∃ (k : ℕ) (Y : Panel 2 H (Fin k)) (f : Y.Map X), f.Mono ∧
      (Matrix.toLin' f.β).range = (Matrix.toLin' (τ.β + 1)).ker ∧
      Y.Sound ∧ Y.Integral ∧ Y.BettiIntegral ∧ Moderate Y.P := by
  let := Clarity.holds
  let := HorizontalClosure.holds
  let A := τ + Panel.Map.id X
  have : Module.Free H.A A.dR.mulVecLin.ker := free_matrix (T := T) (b := b) ht
  obtain ⟨k,Y,f,m,e,i',b'⟩ := integral_kernel A i b₀
  exact ⟨k,Y,f,m,e,Panel.Sound.mono f m s,i',b',moderate_sub f m g⟩

end JSP1045.Prym.Pure
#print axioms JSP1045.Prym.Pure.anti_panel
