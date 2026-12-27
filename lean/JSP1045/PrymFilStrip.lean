import OAI.NumberTheory.Transcendence.Geo.Betti.Path
import JSP1045.PrymNearSpec

/-! A family of loops in a degeneration, parametrized by the
positive square root of time, including the central loop. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set
open scoped unitInterval
open OAI.NumberTheory.Transcendence Betti
variable {X : Type} [TopologicalSpace X] {p : C(X,ℂ)}

structure LiftedLoop (p : C(X,ℂ)) where
  r : ℝ
  pos : 0 < r
  f : C(Ico 0 r × I,X)
  edge : ∀ u, f (u,0) = f (u,1)
  time : ∀ u t, p (f (u,t)) = (u.val:ℂ)^2

namespace LiftedLoop
variable (L : LiftedLoop p)

def atTime (u : Ico 0 L.r) {t : ℂ} (e : (u.val:ℂ)^2 = t) : C(I,fiber p t) :=
  ⟨fun i => ⟨L.f (u,i),(L.time u i).trans e⟩,by fun_prop⟩

def path (u : Ico 0 L.r) {t : ℂ} (e : (u.val:ℂ)^2 = t) :
    Path (L.atTime u e 0) (L.atTime u e 0) :=
  ⟨L.atTime u e,rfl,Subtype.ext (L.edge u).symm⟩

def zero : Ico 0 L.r := ⟨0,le_rfl,L.pos⟩
lemma zero_time : (L.zero.val:ℂ)^2 = 0 := by simp [zero]
abbrev central := L.path L.zero L.zero_time

abbrev nearby {ε : ℝ} (h : ε ∈ Ico 0 L.r) :=
  L.path ⟨ε,h⟩ (t := ((ε^2:ℝ):ℂ)) (Complex.ofReal_pow ε 2).symm

def Represents {Y : Type} [TopologicalSpace Y] {x : Y} (h : Y ≃ₜ fiber p 0) (γ : Path x x) :=
  ∀ z : cohom ℚ (fiber p 0) 1, loopValue L.central z = loopValue (γ.map h.continuous) z

end LiftedLoop
end JSP1045.Prym.Near
