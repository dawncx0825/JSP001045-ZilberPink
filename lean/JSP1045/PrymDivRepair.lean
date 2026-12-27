import JSP1045.PrymDivTwin
/-! Numerators chosen over the curve field prior to specialization.
Global logarithmic sections admit the choice of zero corrections. -/
noncomputable section
set_option maxHeartbeats 210000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Function TopologicalSpace
open OAI.NumberTheory.Transcendence LogSch LogFam Geo
variable {K : Type} [Field K] {P : SNC K} {L : P.bar.X.Line}
    {U V : Opens P.bar.X} {s h : P.bar.X.Raw} {ι : Type} {v : ι → P.bar.X.Raw}

structure Repaired (w : CechPair P U V) (L : P.bar.X.Line) (s h : P.bar.X.Raw)
    (v : ι → P.bar.X.Raw) where
  d : Twin P.bar L U V s w.f 1
  a : Twin P.bar L U V s w.f (ratio s h)
  b : ∀ i, Twin P.bar L U V s w.f (ratio s (v i))
  left : ∀ x, poleMap P x (d.l x) = s x • w.l x
  right : ∀ x, poleMap P x (d.r x) = s x • w.r x

variable [DivisorFacts] (rs : L.Reg s)
    (bd : ∀ x, x ∉ Set.range P.j.hom → ¬ IsUnit (s x))

include rs bd in
theorem CechPair.prepared [HodgeComparison] [IsAffine P.U.X]
    (w : CechPair P U V) (σ : K →+* ℂ) (dim : ∀ x, P.U.π.rdim x = 1)
    (cover : U ⊔ V = ⊤) (rh : (L^2).Reg h) (rv : ∀ i, (L^2).Reg (v i))
    (unit : ∀ x ∈ (U ⊓ V : Opens P.bar.X), IsUnit (s x)) :
    Nonempty (Repaired w L s h v) := by
  have pick (t : P.bar.X.Raw) (ht : (L^2).Reg t) :
      Nonempty (Twin P.bar L U V s w.f (ratio s t)) := by
    obtain ⟨F⟩ := w.repair σ dim cover rs ht unit
    obtain ⟨q,_⟩ := F.twin rs bd
    exact ⟨q⟩
  obtain ⟨d,l,r⟩ := w.initial.twin rs bd
  exact ⟨⟨d,Classical.choice (pick h rh),fun i => Classical.choice (pick _ (rv i)),l,r⟩⟩

def logPair (U V : Opens P.bar.X) {w : (logOmega P).Raw}
    (reg : ∀ x, (logOmega P).RegAt x w) : CechPair P U V where
  l := w
  r := w
  f := 0
  left := fun {x} _ => reg x
  right := fun {x} _ => reg x
  reg := fun {x} _ => P.bar.X.𝒪.regAt_zero x
  glued x _ := by simp

def emptyTwin {S : Scheme.{0}} {X : SFT S} (L : X.X.Line) (U V : Opens X.X)
    (s f : X.X.Raw) : Twin X L U V s 0 f where
  l := 0
  r := 0
  left := fun {x} _ => ((omega X).twist L).regAt_zero x
  right := fun {x} _ => ((omega X).twist L).regAt_zero x
  sub x _ := by simp [correction]

include rs bd in
theorem prepared_log (U V : Opens P.bar.X) (h : P.bar.X.Raw) (v : ι → P.bar.X.Raw)
    {w : (logOmega P).Raw} (reg : ∀ x, (logOmega P).RegAt x w) :
    ∃ E : Repaired (logPair U V reg) L s h v, E.d.l = E.d.r ∧
      E.a.l = 0 ∧ E.a.r = 0 ∧ ∀ i, (E.b i).l = 0 ∧ (E.b i).r = 0 := by
  obtain ⟨u,hu,ru⟩ := multiply_log P rs bd w
  let d : Twin P.bar L U V s 0 1 :=
    ⟨u,u,fun {x} _ => ru x (reg x),fun {x} _ => ru x (reg x),
      fun x _ => by simp [correction]⟩
  exact ⟨⟨d,emptyTwin L U V s _,fun i => emptyTwin L U V s _,hu,hu⟩,
    rfl,rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.CechPair.prepared
#print axioms JSP1045.Prym.Graph.prepared_log
