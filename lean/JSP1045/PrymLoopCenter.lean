import JSP1045.PrymLoopVaryParts

noncomputable section
namespace JSP1045.Prym.Near.Vary
open Set
open scoped unitInterval

abbrev Center {X B : Type} [TopologicalSpace X]
    (p : C(X,ℂ)) (base : X → B) (q : ℂ × I → B) :=
  {x : X // p x = 0 ∧ base x = q (0,0)}

variable {X B : Type} [TopologicalSpace X] {p : C(X,ℂ)}
  {base : X → B} {q : ℂ × I → B}

namespace Loop
variable (L : Loop p base q)
def zero : Ico 0 L.r × I := (⟨0,le_rfl,L.pos⟩,0)
def centralPoint (s : I) : Center p base q :=
  ⟨L.f (L.zero,s),by simpa [zero] using L.time L.zero s,
    by simpa [zero] using L.project L.zero s⟩
def central : Path (L.centralPoint 0) (L.centralPoint 0) where
  toFun := L.centralPoint
  continuous_toFun := by unfold centralPoint; fun_prop
  source' := rfl
  target' := Subtype.ext (L.edge L.zero).symm
end Loop
end JSP1045.Prym.Near.Vary
