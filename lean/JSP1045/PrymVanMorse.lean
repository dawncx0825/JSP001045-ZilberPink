import JSP1045.PrymVanNormal
import JSP1045.PrymDivClock

/-! Suspending a simple critical point of the time on the curve gives
an ordinary two-variable Morse point on the pencil's double cover. -/
noncomputable section
namespace JSP1045.Prym.Vanishing
open OAI.NumberTheory.Transcendence Analytic Betti MumfordTate.M.Pencil
open Set Function Filter Topology

variable {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y]

lemma morse_open {ι : Y → M} (hi : IsOpenEmbedding ι) {x : Y}
    {f : Y → ℂ} {g : M → ℂ} (e : ∀ z, g (ι z) = f z)
    (h : MorseAt 1 f x) : MorseAt 1 g (ι x) := by
  have : Nonempty Y := ⟨x⟩
  let d := hi.toOpenPartialHomeomorph ι
  have hx : x ∈ d.source := trivial
  have dx : d.symm (ι x) = x := d.left_inv hx
  obtain ⟨r,hr,z,eq⟩ := h
  refine ⟨d.symm.trans r,⟨d.map_source hx,show d.symm (ι x) ∈ r.source by rwa [dx]⟩,?_,?_⟩
  · change r (d.symm (ι x)) = 0
    rwa [dx]
  · intro y hy
    have hh := eq (d.symm y) hy.2
    rw [← e,← e,show ι (d.symm y) = y from d.right_inv hy.1] at hh
    exact hh

private def pair : EuclideanSpace ℂ (Fin 1) × ℂ ≃ₜ EuclideanSpace ℂ (Fin 2) :=
  (((EuclideanSpace.equiv (Fin 1) ℂ).toHomeomorph.trans (Homeomorph.funUnique _ _)).prodCongr
    (Homeomorph.refl ℂ)).trans
      (Homeomorph.finTwoArrow.symm.trans (EuclideanSpace.equiv (Fin 2) ℂ).symm.toHomeomorph)

lemma Equation.morse {q : C(Y,M)} (E : Equation q) (fr : E.Frames)
    (y : Y) (n : E.B (q y) ≠ 0) (zero : E.u y = 0)
    (mor : MorseAt 1 E.clock (q y)) : MorseAt 2 E.t y := by
  obtain ⟨r,hy,hr⟩ := E.normal_coordinates fr y n
  obtain ⟨d,hx,dx,eq⟩ := mor
  obtain ⟨r1,r2,rz⟩ := hr y hy
  have m : (r y).1 ∈ d.source := r1.symm ▸ hx
  let J := (r.trans (d.prod (OpenPartialHomeomorph.refl ℂ))).trans pair.toOpenPartialHomeomorph
  have j0 (z) : J z 0 = d (r z).1 0 := rfl
  have j1 (z) : J z 1 = (r z).2 := rfl
  refine ⟨J,⟨⟨hy,m,trivial⟩,trivial⟩,?_,?_⟩
  · ext i
    fin_cases i
    · change J y 0 = 0
      rw [j0,r1,dx]; rfl
    · exact (j1 y).trans (rz zero)
  · intro z hz
    obtain ⟨a,b,-⟩ := hr z hz.1.1
    have u := eq (r z).1 hz.1.2.1
    rw [Fin.sum_univ_one] at u
    rw [Fin.sum_univ_two,j0,j1,b,r2,rz zero,← a,u]
    ring

end JSP1045.Prym.Vanishing
#print axioms JSP1045.Prym.Vanishing.Equation.morse
