import JSP1045.PrymDivGluePeriod
import JSP1045.PrymDivWinGerm
import JSP1045.PrymDivFamilyClass
import JSP1045.PrymDivRayObserve
import JSP1045.PrymNodeColumnAxis

/-! The transition of the two Čech representatives on every nearby
curve comes from a continuous function on the part of the whole
cover lying over the same coefficient point. -/
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 210000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Function Set TopologicalSpace Filter _root_.Topology
open OAI.NumberTheory.Transcendence Cell Betti Geo
open Near.Vary
local notation "𝓕" => 𝓝[>] (0:ℝ)
def EdgeCocycles {R : Type} [CommRing R] {Z : SchFT R}
    {U V : TopologicalSpace.Opens Z.X} {u w : (omega Z).Raw} {g : Z.X.Raw}
    (a : Patched (od Z) U V u w g) : Prop :=
  ∀ σ : R →+* ℂ,
    ∃ c d, (cochain ℂ (Z.pt (Sp.pt σ))).Cycle c ∧
      (cochain ℂ (Z.pt (Sp.pt σ))).Cycle d ∧
      (cochain ℂ (Z.pt (Sp.pt σ))).cl c = rawN Z σ 1 a.realizedN ∧
      (cochain ℂ (Z.pt (Sp.pt σ))).cl d = rawN Z σ 1 a.realizedN ∧
      (∀ x : Z.pt (Sp.pt σ), x.val.support ∈ U → LocalPrimitive Z (Sp.pt σ) c u x) ∧
      (∀ x : Z.pt (Sp.pt σ), x.val.support ∈ V → LocalPrimitive Z (Sp.pt σ) d w x) ∧
      ∀ {x y : Z.pt (Sp.pt σ)} (p : Path x y), x.val.support ∈ (U ⊓ V : TopologicalSpace.Opens Z.X) →
        y.val.support ∈ (U ⊓ V : TopologicalSpace.Opens Z.X) →
        pathEval p c - pathEval p d = y.val.eval g - x.val.eval g

variable {S : Scheme.{0}} {A : SFT S} {L : A.X.Line}
    {Y : Scheme.{0}} {K R : Type} [Field K] [CommRing R]
    {P : SchFT K} {σ : Sp K ⟶ S}
    (a : SFT.Cart σ P A) (d : Y ⟶ A.X) (w : (Sp K).pt ℂ)
    {s : A.X.Raw} {y : Y.Raw} {f : P.X.Raw}
    {U V : TopologicalSpace.Opens P.X} {U₀ V₀ : Set (Y.pt ℂ)}

lemma crossing_good (unit : ∀ x ∈ (U ⊓ V : TopologicalSpace.Opens P.X), IsUnit ((a.hom.rawMap s) x))
    (l : ∀ z : fixedPart (A := A) d (σ.pt w), z.val ∈ U₀ ↔ (projectPart a d w z).val.support ∈ U)
    (r : ∀ z : fixedPart (A := A) d (σ.pt w), z.val ∈ V₀ ↔ (projectPart a d w z).val.support ∈ V)
    (z : fixedPart (A := A) d (σ.pt w)) (hz : z.val ∈ U₀ ∩ V₀) :
    IsUnit (s (d z.val.support)) ∧ (projectPart a d w z).val.support ∈ (U ⊓ V : TopologicalSpace.Opens P.X) := by
  have h : (projectPart a d w z).val.support ∈ (U ⊓ V : TopologicalSpace.Opens P.X) :=
    ⟨(l z).mp hz.1,(r z).mp hz.2⟩
  have k := (isUnit_map_iff (a.hom.mapOs _) _).mp (unit _ h)
  refine ⟨?_,h⟩
  have e := congrArg pt.support (projectPart_eq a d w z)
  change a.hom (projectPart a d w z).val.support = d z.val.support at e
  rw [← e]
  exact k

variable {X Y' : SchFT R} {φ : Sp R ⟶ Sp K}
    (p : Y' ⟶ X) (q : SFT.Cart φ X P) (j : Y'.X ⟶ Y)
    (jover : j ≫ d = p.hom ≫ q.hom ≫ a.hom)

include jover in
lemma point_match (z : Y'.X.pt ℂ)
    (h : φ.pt (Y'.π.pt z) = w) :
    ∃ hz : j.pt z ∈ fixedPart (A := A) d (σ.pt w),
      (projectPart a d w ⟨j.pt z,hz⟩).val = q.hom.pt (p.hom.pt z) := by
  have e : d.pt (j.pt z) = a.hom.pt (q.hom.pt (p.hom.pt z)) := by
    rw [← pt.pt_comp,jover,pt.pt_comp,pt.pt_comp]
  have k : P.π.pt (q.hom.pt (p.hom.pt z)) = w := by
    rw [← pt.pt_comp q.hom,q.over,pt.pt_comp,← pt.pt_comp p.hom,p.over,h]
  have hz : j.pt z ∈ fixedPart (A := A) d (σ.pt w) := by
    change A.π.pt (d.pt _) = _
    rw [e,← pt.pt_comp a.hom,a.over,pt.pt_comp,k]
  refine ⟨hz,a.pb.pt_ext ((projectPart_eq a d w _).trans e) ?_⟩
  exact (projectPart a d w ⟨_,hz⟩).property.trans k.symm

variable [Smooth Y'.π] [Geo.Comparison] [T2Space (S.pt ℂ)]

include jover in
theorem window_cocycles
    (unit : ∀ x ∈ (U ⊓ V : TopologicalSpace.Opens P.X), IsUnit ((a.hom.rawMap s) x))
    (hs : L.Reg s) (hy : (d.lineMap L).Reg y) (hf : P.X.RegOn (U ⊓ V : TopologicalSpace.Opens P.X) f)
    (hu : IsOpen U₀) (hv : IsOpen V₀)
    (l : ∀ z : fixedPart (A := A) d (σ.pt w), z.val ∈ U₀ ↔ (projectPart a d w z).val.support ∈ U)
    (r : ∀ z : fixedPart (A := A) d (σ.pt w), z.val ∈ V₀ ↔ (projectPart a d w z).val.support ∈ V)
    {m n : (omega Y').Raw}
    (a₀ : Patched (od Y') (p.hom ⁻¹ᵁ (q.hom ⁻¹ᵁ U)) (p.hom ⁻¹ᵁ (q.hom ⁻¹ᵁ V)) m n
      (overlap p (q.hom.rawMap (a.hom.rawMap s)) (j.rawMap y) (q.hom.rawMap f)))
    (cocycles : EdgeCocycles a₀)
    (t : ℝ → R →+* ℂ) (coef : ∀ᶠ ε in 𝓕, φ.pt (Sp.pt (t ε)) = w) :
    let Z := fun ε => Y'.pt (Sp.pt (t ε))
    ∃ c b : ∀ ε, (cochain ℂ (Z ε)).E 1,
      (∀ ε, (cochain ℂ (Z ε)).Cycle (c ε) ∧ (cochain ℂ (Z ε)).cl (c ε) = rawN Y' (t ε) 1 a₀.realizedN) ∧
      (∀ ε, (cochain ℂ (Z ε)).Cycle (b ε) ∧ (cochain ℂ (Z ε)).cl (b ε) = rawN Y' (t ε) 1 a₀.realizedN) ∧
      (∀ᶠ ε in 𝓕, ∀ x : Z ε, j.pt x.val ∈ U₀ → LocalPrimitive Y' (Sp.pt (t ε)) (c ε) m x) ∧
      (∀ᶠ ε in 𝓕, ∀ x : Z ε, j.pt x.val ∈ V₀ → LocalPrimitive Y' (Sp.pt (t ε)) (b ε) n x) ∧
      Border (Z := Z) (fun _ x => j.pt x.val) c b U₀ V₀ (crossingValue a d w s y f) := by
  let Z := fun ε => Y'.pt (Sp.pt (t ε))
  choose c b hc hb ec eb pc pb jump using fun ε => cocycles (t ε)
  have info (ε) (h : φ.pt (Sp.pt (t ε)) = w) (x : Z ε) :
      (j.pt x.val ∈ fixedPart (A := A) d (σ.pt w)) ∧
      (j.pt x.val ∈ U₀ ↔ q.hom (p.hom x.val.support) ∈ U) ∧
      (j.pt x.val ∈ V₀ ↔ q.hom (p.hom x.val.support) ∈ V) := by
    obtain ⟨hz,e⟩ := point_match a d w p q j jover x.val
      ((congrArg φ.pt x.property).trans h)
    have lu := l ⟨_,hz⟩
    have rv := r ⟨_,hz⟩
    rw [e] at lu rv
    exact ⟨hz,lu,rv⟩
  refine ⟨c,b,fun ε => ⟨hc ε,ec ε⟩,fun ε => ⟨hb ε,eb ε⟩,?_,?_,?_⟩
  · exact coef.mono fun ε h x k => pc ε x ((info ε h x).2.1.mp k)
  · exact coef.mono fun ε h x k => pb ε x ((info ε h x).2.2.mp k)
  have k := crossing_good a d w unit l r
  refine Border.of_continuous (fixedPart_closed (A := A) d (σ.pt w)) hu hv
    (crossingValue_cont a d w hs hy (fun z hz => ⟨(k z hz).1,hf _ (k z hz).2⟩)) ?_
  filter_upwards [coef] with ε eh
  refine ⟨fun x => (info ε eh x).1,?_⟩
  intro x x' γ hx hx'
  have h (z : Z ε) (hz : j.pt z.val ∈ U₀ ∩ V₀) :
      z.val.eval (overlap p (q.hom.rawMap (a.hom.rawMap s)) (j.rawMap y) (q.hom.rawMap f)) =
        crossingValue a d w s y f (j.pt z.val) := by
    apply crossingValue_overlap a d w p q.hom j s y f z.val
    · rw [← pt.pt_comp,jover,pt.pt_comp,pt.pt_comp]
    · rw [← pt.pt_comp q.hom,q.over,pt.pt_comp,← pt.pt_comp p.hom,p.over,z.property,eh]
    exact (k ⟨_,(info ε eh z).1⟩ hz).1
  have openAt (z : Z ε) (hz : j.pt z.val ∈ U₀ ∩ V₀) :
      q.hom (p.hom z.val.support) ∈ (U ⊓ V : TopologicalSpace.Opens P.X) :=
    ⟨(info ε eh z).2.1.mp hz.1,(info ε eh z).2.2.mp hz.2⟩
  exact (jump ε γ (openAt x hx) (openAt x' hx')).trans (congrArg₂ (· - ·) (h x' hx') (h x hx))

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.window_cocycles
end


