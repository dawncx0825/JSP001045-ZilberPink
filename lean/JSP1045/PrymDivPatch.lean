import OAI.NumberTheory.Transcendence.Geo.Log.Diff
import Mathlib.Tactic.Module

/-! Correct a two-open cocycle in a quadratic smoothing.
The factor of two in the primitive avoids division in the coefficient ring. -/
noncomputable section
set_option maxHeartbeats 180000
namespace JSP1045.Prym.Graph
open OAI.NumberTheory.Transcendence
variable {A B : Type} [CommRing A] [CommRing B] {P : Prelog A} {Q : Prelog B}
    {D : Diff P} {E : Diff Q} {φ : A →+* B} {ψ : P.Hom Q φ}

def correction (D : Diff P) (f a : A) : D.Omega :=
  a • (D.dx f + D.dx f) + f • D.dx a

theorem correction_const (t f : A) (h : D.dx t = 0) :
    correction D f t = t • (D.dx f + D.dx f) := by
  rw [correction,h,smul_zero,add_zero]

theorem correction_pencil (t f a b : A) (h : D.dx t = 0) :
    correction D f (1 - t*a - t^2*b) =
      (D.dx f + D.dx f) - t • correction D f a - t^2 • correction D f b := by
  simp only [correction,map_sub,D.dx_one,pow_two,D.dx_mul,h,smul_zero,add_zero]
  module

theorem correction_pull (e : D.Allows E ψ) (f a : A) :
    e.omegaMap (correction D f a) = correction E (φ f) (φ a) := by
  simp only [correction,map_add,map_smulₛₗ,e.omegaMap_dx]

theorem correction_square (r f : A) :
    correction D f (r^2) = r • D.dx (r*f + r*f) := by
  rw [correction,pow_two,D.dx_mul,map_add,D.dx_mul]
  module

theorem patch_log {Q' : Prelog A} {F : Diff Q'} {σ : A →+* A}
    {χ : P.Hom Q' σ} (e : D.Allows E ψ) (j : D.Allows F χ) (eq : σ = RingHom.id A)
    (inj : Function.Injective j.omegaMap) (t f a b s : A) (r y : B)
    (ht : F.dx t = 0) (hr : φ (1 - t*a - t^2*b) = r^2) (hy : y = φ s * r)
    (x₁ x₂ a₁ a₂ b₁ b₂ : F.Omega)
    (hx : x₁ - x₂ = F.dx f + F.dx f)
    (ha : a₁ - a₂ = correction F f a) (hb : b₁ - b₂ = correction F f b)
    (c₁ c₂ : D.Omega)
    (hc₁ : j.omegaMap c₁ = s • (x₁ - t • a₁ - t^2 • b₁))
    (hc₂ : j.omegaMap c₂ = s • (x₂ - t • a₂ - t^2 • b₂))
    (u v : E.Omega)
    (hu : y • u = e.omegaMap c₁) (hv : y • v = e.omegaMap c₂)
    (mono : Function.Injective (fun m : E.Omega => y • m)) :
    u - v = E.dx (r * φ f + r * φ f) := by
  subst σ
  have c : c₁ - c₂ = s • correction D f (1 - t*a - t^2*b) := by
    apply inj
    rw [map_sub,hc₁,hc₂,map_smulₛₗ,correction_pull,RingHom.id_apply,RingHom.id_apply,
      RingHom.id_apply,correction_pencil t f a b ht,← hx,← ha,← hb]
    simp only [smul_sub]
    module
  apply mono
  change y • (u - v) = y • E.dx _
  rw [smul_sub,hu,hv,← map_sub,c,map_smulₛₗ,correction_pull,hr,
    correction_square,hy,mul_smul]

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.patch_log
