import OAI.NumberTheory.Transcendence.Deep.Frob.Units
import JSP1045.PrymDivNecessary
import JSP1045.PrymDivOmega
import OAI.NumberTheory.Transcendence.Geo.Ideal.Smooth

/-! A twisted regular differential on a relative curve lifts to an
honest differential on its smooth double cover, by division by the root. -/
noncomputable section
set_option maxHeartbeats 430000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Function Filter Topology
open OAI.NumberTheory.Transcendence LogSch LogFam
open scoped nonZeroDivisors
variable {S : Scheme.{0}} {X Y : SFT S}

abbrev od (X : SFT S) := ((LogFam.ofSFT S).obj X).diff
abbrev omega (X : SFT S) : ModSh X.X.𝒪 := (od X).omega
def differential (p : Y ⟶ X) : ModSh.Map p.hom.map𝒪 (omega X) (omega Y) :=
  (LogFam.Map.allows ((LogFam.ofSFT S).map p)).omegaMap

lemma scalar_mono {x : Y.X} (hy : Y.π.SmoothAt x) {a : Y.X.Os x}
    (ha : a ∈ (Y.X.Os x)⁰) : Injective (fun m : omega Y x => a • m) := by
  have B : Nonempty (Module.Basis (Fin (Y.π.rdim x)) (Y.X.Os x) (omega Y x)) :=
    ((LogFam.ofSFT S).obj Y).exists_strict_basis (unitsMap_strict Y.π x) hy
  obtain ⟨b⟩ := B
  intro u v h
  apply b.repr.injective
  ext i
  apply (mul_cancel_left_mem_nonZeroDivisors ha).mp
  have e := congrArg (b.coord i) h
  change b.coord i (a • u) = b.coord i (a • v) at e
  rw [map_smul,map_smul] at e
  exact e

variable [IsLocallyNoetherian X.X] [Smooth X.π] [Smooth Y.π]
    {L : X.X.Line} {d : X.X.Raw} {y : Y.X.Raw} (p : Y ⟶ X)
    (r : RootUniversal L d p.hom y) (rd : (L^2).Reg d)
    (two : ∀ x, IsUnit (2 : X.X.Os x))

include r rd two in
theorem lift_differential (dim : ∀ x, X.π.rdim x = 1)
    (w : (omega X).Raw) :
    ∃ m : (omega Y).Raw, y • m = (differential p).rawMap w ∧
      ∀ x, (omega X).TwRegAt L (p.hom x) w → (omega Y).RegAt x m := by
  have smooth (x : Y.X) : (p.hom ≫ X.π).SmoothAt x := by
    rw [p.over]
    exact Y.π.smoothAt _
  have coord (x : Y.X) (h : ¬ IsUnit (y x)) :=
    r.simple_branch rd (X.π.smoothAt _) (smooth x) (two _)
      (mt (r.toRoot.unit_iff x).mpr h)
  have mono (x : Y.X) : Injective (fun m : omega Y x => y x • m) := by
    apply scalar_mono (Y.π.smoothAt x)
    by_cases h : IsUnit (y x)
    · exact isRegular_iff_mem_nonZeroDivisors.mp h.isRegular
    · exact (r.ramified rd (mt (r.toRoot.unit_iff x).mpr h) (coord x h)).1.mem_nonZeroDivisors ()
  have div (x : Y.X) : ∃ m : omega Y x, y x • m = (differential p).rawMap w x := by
    by_cases h : IsUnit (y x)
    · obtain ⟨u,hu⟩ := h
      exact ⟨(u⁻¹).val • (differential p).rawMap w x,by rw [← hu,← mul_smul,Units.mul_inv,one_smul]⟩
    · have he : p.hom.mapOs x (d (p.hom x)) = (y x)^2 := congrFun r.sq.symm x
      have c := (coord x h).chart (by simp [dim])
      exact branch_differential (LogFam.Map.allows ((LogFam.ofSFT S).map p) x)
        _ _ he (rank_one ((LogFam.ofSFT S).obj X) (unitsMap_strict X.π _) c) _
  obtain ⟨m,e,reg⟩ := unframe (M := omega Y) y r.reg mono _ div
  exact ⟨m,e,fun x hw => reg x (((differential p).twist L).regAt hw)⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.lift_differential
