import JSP1045.PrymDivPoles
import OAI.NumberTheory.Transcendence.Geo.Smooth.Split
import OAI.NumberTheory.Transcendence.Geo.Ideal.Decompose
import OAI.NumberTheory.Transcendence.Geo.Ideal.Line

/-! The pole-clearing hypothesis is set-theoretic on an SNC curve
over a field. Combine it with division at branch points. -/
noncomputable section
set_option maxHeartbeats 290000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Function Module
open OAI.NumberTheory.Transcendence LogSch LogFam
open Scheme.IdealSheafData
variable {K : Type} [Field K] (P : SNC K) {L : P.bar.X.Line} {s : P.bar.X.Raw}

theorem boundary_order (rs : L.Reg s)
    (h : ∀ x, x ∉ Set.range P.j.hom → ¬ IsUnit (s x))
    (x : P.bar.X) (i : P.Label) : s x ∈ (P.D i).stalk x := by
  obtain ⟨I,hI⟩ := exists_ideal_line rs
  have := P.snc.reduced_label i
  have le : I ≤ P.D i := by
    apply le_iff_support.mpr
    intro y hy
    rw [mem_support_iff_stalk_ne_top,hI,Ne,Ideal.span_singleton_eq_top]
    exact h y (fun e => (P.range y).mp e i hy)
  apply (le_iff_stalk _ _).mp le x
  rw [hI]
  exact Ideal.subset_span rfl

variable [DivisorFacts]

theorem multiply_log (rs : L.Reg s)
    (h : ∀ x, x ∉ Set.range P.j.hom → ¬ IsUnit (s x)) (w : (logOmega P).Raw) :
    ∃ a : (omega P.bar).Raw, (∀ x, poleMap P x (a x) = s x • w x) ∧
      ∀ x, (logOmega P).RegAt x w → (omega P.bar).TwRegAt L x a := by
  refine untwist (M := omega P.bar) (N := logOmega P)
    (fun x => poleMap P x) ?_ s rs
    (fun x => pole_clear P x (s x) (boundary_order P rs h x)) w
  intro x m hm
  have eq : (𝟙 P.bar.X : P.bar.X ⟶ P.bar.X).lineMap L = L := by
    rw [Scheme.Hom.id_lineMap];rfl
  have E := ((poleMap P).twist L).regAt (x := x) (s := m) hm
  change (logOmega P).TwRegAt ((𝟙 P.bar.X : P.bar.X ⟶ P.bar.X).lineMap L) x
    (fun t => poleMap P t (m t)) at E
  rw [eq] at E
  exact E

variable {Y : SchFT K} [Smooth Y.π] {d : P.bar.X.Raw} {y : Y.X.Raw}

theorem log_lift (p : Y ⟶ P.bar) (r : RootUniversal L d p.hom y) (rd : (L^2).Reg d)
    (two : ∀ x, IsUnit (2 : P.bar.X.Os x)) (dim : ∀ x, P.bar.π.rdim x = 1)
    (rs : L.Reg s) (h : ∀ x, x ∉ Set.range P.j.hom → ¬ IsUnit (s x))
    (w : (logOmega P).Raw) :
    ∃ a : (omega P.bar).Raw, ∃ m : (omega Y).Raw,
      (∀ x, poleMap P x (a x) = s x • w x) ∧
      y • m = (differential p).rawMap a ∧
      ∀ x, (logOmega P).RegAt (p.hom x) w → (omega Y).RegAt x m := by
  obtain ⟨a,ha,ra⟩ := multiply_log P rs h w
  obtain ⟨m,hm,rm⟩ := lift_differential p r rd two dim a
  exact ⟨a,m,ha,hm,fun x e => rm x (ra _ e)⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.log_lift
