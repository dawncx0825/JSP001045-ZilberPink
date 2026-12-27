import JSP1045.PrymNodeOpen

/-! A two-dimensional slice of the space of sections. Solving two
evaluation equations gives an open chart that contains all ordered
pairs over the original parameter. -/
noncomputable section
namespace JSP1045.Prym.NodeOrbit
open OAI.NumberTheory.Transcendence Betti Analytic

variable {A : Type} [TopologicalSpace A] [Plots A]

structure Plane (A : Type) [TopologicalSpace A] [Plots A] where
  w : A → ℂ
  c : A → ℂ
  d : A → ℂ
  good : ℂ × ℂ → ℂ
  hw (t) : HolAt w t
  hc (t) : HolAt c t
  hd (t) : HolAt d t
  hg (z) : HolAt good z
  base : good 0 ≠ 0

namespace Plane
variable (a : Plane A)

def det (v : A × A) := a.c v.1 * a.d v.2 - a.d v.1 * a.c v.2
def eqn (t : A) (p : ℂ × ℂ) := a.w t + p.1 * a.c t + p.2 * a.d t
def solve (v : A × A) : ℂ × ℂ :=
  ((a.d v.1 * a.w v.2 - a.w v.1 * a.d v.2) * (a.det v)⁻¹,
   (a.w v.1 * a.c v.2 - a.c v.1 * a.w v.2) * (a.det v)⁻¹)

lemma solves (v : A × A) (e : a.det v ≠ 0) :
    a.eqn v.1 (a.solve v) = 0 ∧ a.eqn v.2 (a.solve v) = 0 := by
  constructor <;> simp only [eqn,solve] <;> field_simp <;> unfold det <;> ring

lemma at_root (i j : A) (hi : a.w i = 0) (hj : a.w j = 0) : a.solve (i,j) = 0 := by
  simp [solve,hi,hj]

lemma hdet (v : A × A) : HolAt a.det v :=
  (((a.hc _).comp regAt_fst).mul ((a.hd _).comp regAt_snd)).sub
    (((a.hd _).comp regAt_fst).mul ((a.hc _).comp regAt_snd))

lemma hsolve (v : A × A) (e : a.det v ≠ 0) : HolAt a.solve v :=
  (((((a.hd _).comp regAt_fst).mul ((a.hw _).comp regAt_snd)).sub
    (((a.hw _).comp regAt_fst).mul ((a.hd _).comp regAt_snd))).mul
      ((a.hdet v).inv e)).prodMk
    (((((a.hw _).comp regAt_fst).mul ((a.hc _).comp regAt_snd)).sub
      (((a.hc _).comp regAt_fst).mul ((a.hw _).comp regAt_snd))).mul ((a.hdet v).inv e))

abbrev pairs := {v : A × A | a.det v ≠ 0}
abbrev domain := {v : a.pairs | a.good (a.solve v.val) ≠ 0}
abbrev allowed := {p | a.good p ≠ 0}
def incl : C(a.domain,A × A) := (subVal a.pairs).comp (subVal a.domain)
def coeff : C(a.domain,a.allowed) :=
  have h : Continuous (a.solve ∘ a.incl) := continuous_iff_continuousAt.mpr
    (fun z => (a.hsolve (a.incl z) z.val.property).continuousAt.comp
      a.incl.continuous.continuousAt)
  ⟨fun z => ⟨a.solve z.val.val,z.property⟩,h.subtype_mk _⟩

def label (i j : A) (hi : a.w i = 0) (hj : a.w j = 0) (e : a.det (i,j) ≠ 0) :
    a.domain :=
  ⟨⟨(i,j),e⟩,by change a.good (a.solve (i,j)) ≠ 0; rw [a.at_root i j hi hj]; exact a.base⟩

lemma paths [CManifold A] [PathConnectedSpace A] (z : a.domain) : PathsOnto a.incl := by
  have p : PathsOnto (subVal a.pairs) := .nonzero a.hdet z.val.property
  have := p.connected z.val
  have : CManifold a.pairs := cManifold_subtype (open_nonzero a.hdet)
  have g (v : a.pairs) : HolAt (fun t : a.pairs => a.good (a.solve t.val)) v :=
    (a.hg _).comp ((a.hsolve v.val v.property).comp regAt_subtype_val)
  exact p.comp (.nonzero g z.property)

end Plane
end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.Plane.solves
#print axioms JSP1045.Prym.NodeOrbit.Plane.paths
