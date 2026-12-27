import JSP1045.PrymDivDiagonal
import JSP1045.PrymDivAntiOmega
import OAI.NumberTheory.Transcendence.Geo.Log.Boundary
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed

/-! Absorbing logarithmic poles by a branch section. The section
need only vanish along each label of the boundary divisor. -/
noncomputable section
set_option maxHeartbeats 340000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Function Module
open OAI.NumberTheory.Transcendence LogSch LogFam
open scoped nonZeroDivisors
variable {K : Type} [Field K] (P : SNC K)

abbrev logOmega : ModSh P.bar.X.𝒪 := P.family.diff.omega

def poleMap : ModSh.Map (𝟙 P.bar.X : P.bar.X ⟶ P.bar.X).map𝒪
    (omega P.bar) (logOmega P) :=
  (LogFam.Map.allows P.logForget).omegaMap

lemma pole_dx (x : P.bar.X) (a : P.bar.X.Os x) :
    poleMap P x (((od P.bar).stalk x).dx a) = (P.family.diff.stalk x).dx a :=
  ((LogFam.Map.allows P.logForget x).omegaMap_dx a).trans
    (congrArg (P.family.diff.stalk x).dx (DFunLike.congr_fun (Scheme.Hom.id_mapOs x) a))

variable [DivisorFacts]

theorem pole_clear (x : P.bar.X) (s : P.bar.X.Os x)
    (hs : ∀ i, s ∈ (P.D i).stalk x) :
    Injective (poleMap P x) ∧ ∀ v, ∃ u, poleMap P x u = s • v := by
  let I := Scheme.Hom.active x P.D
  choose z hz using fun i : I => P.boundary.exists_generates x i.val
  have H := P.snc.sncAt x
  let t : I → P.bar.X.Os x := P.family.total.α x ∘ z
  have c := H.coord_of_gens (t := t) hz
  have := c.finite
  obtain ⟨y,cy⟩ := c.exists_chart
  have chart := P.boundary.free_active z hz
  let a := ((LogFam.ofSFT (Sp K)).obj P.bar).strictBasis (unitsMap_strict P.bar.π x) cy
  let b := P.family.freeBasis (trivialAt_units _ _) chart cy
  refine diagonal a b (Scheme.Hom.id_mapOs x) (poleMap P x)
    (Sum.elim t (fun _ => 1)) ?_ ?_ s ?_
  · intro j
    have ha : a j = ((od P.bar).stalk x).dx (Sum.elim t y j) :=
      ((LogFam.ofSFT (Sp K)).obj P.bar).strictBasis_apply (unitsMap_strict P.bar.π x) cy j
    have hb : b j = Sum.elim ((P.family.diff.stalk x).dlog ∘ z)
        ((P.family.diff.stalk x).dx ∘ y) j :=
      P.family.freeBasis_apply (trivialAt_units _ _) chart cy j
    erw [ha,hb,pole_dx]
    cases j with
    | inl i => exact (P.family.diff.stalk x).dx_α (z i)
    | inr i => exact (one_smul _ _).symm
  · rintro (i|i)
    · exact c.mem_nonZeroDivisors i
    · exact one_mem _
  · rintro (i|i)
    · exact Ideal.mem_span_singleton.mp (show s ∈ Ideal.span {t i} from
        (show (P.D i.val).stalk x = Ideal.span {t i} from hz i) ▸ hs i.val)
    · exact one_dvd _

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.pole_clear
