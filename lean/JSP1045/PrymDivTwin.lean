import JSP1045.PrymDivPatchFamily

/-! Twisted numerators with an explicit overlap formula. The numerator
data can be pulled to any coefficient extension before assembling the
pencil, even when the new base is not a field. -/
noncomputable section
set_option maxHeartbeats 210000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Function TopologicalSpace
open OAI.NumberTheory.Transcendence LogSch LogFam

structure Twin {S : Scheme.{0}} (X : SFT S) (L : X.X.Line) (U V : Opens X.X)
    (s f a : X.X.Raw) where
  l : (omega X).Raw
  r : (omega X).Raw
  left : (omega X).TwRegOn L U l
  right : (omega X).TwRegOn L V r
  sub : ∀ x ∈ (U ⊓ V : Opens X.X),
    l x - r x = s x • correction ((od X).stalk x) (f x) (a x)

lemma clear_overlap {A : Type} [CommRing A] {P Q : Prelog A}
    {D : Diff P} {F : Diff Q} {σ : A →+* A} {χ : P.Hom Q σ}
    (j : D.Allows F χ) (eq : σ = RingHom.id A)
    (inj : Injective j.omegaMap) (s f a : A)
    (u v : D.Omega) (g h : F.Omega)
    (hu : j.omegaMap u = s • g) (hv : j.omegaMap v = s • h)
    (e : g - h = correction F f a) :
    u - v = s • correction D f a := by
  subst σ
  apply inj
  rw [map_sub,hu,hv,← smul_sub,e,map_smulₛₗ,correction_pull]
  rfl

variable {K : Type} [Field K] {P : SNC K} {L : P.bar.X.Line}
    {U V : Opens P.bar.X} {s a : P.bar.X.Raw} [DivisorFacts]
    {w : CechPair P U V}

theorem Repair.twin (A : Repair w a) (rs : L.Reg s)
    (bd : ∀ x, x ∉ Set.range P.j.hom → ¬ IsUnit (s x)) :
    ∃ D : Twin P.bar L U V s w.f a,
      (∀ x, poleMap P x (D.l x) = s x • A.l x) ∧
      (∀ x, poleMap P x (D.r x) = s x • A.r x) := by
  obtain ⟨u,hu,ru⟩ := multiply_log P rs bd A.l
  obtain ⟨v,hv,rv⟩ := multiply_log P rs bd A.r
  refine ⟨⟨u,v,fun {x} h => ru x (A.left h),fun {x} h => rv x (A.right h),?_⟩,hu,hv⟩
  intro x hx
  exact clear_overlap (LogFam.Map.allows P.logForget x) (Scheme.Hom.id_mapOs x)
    (pole_clear P x (s x) (boundary_order P rs bd x)).1 _ _ _ _ _ _ _ (hu x) (hv x) (A.delta x hx)

def CechPair.initial (w : CechPair P U V) : Repair w 1 where
  l := w.l
  r := w.r
  left := w.left
  right := w.right
  delta x hx := by
    rw [w.glued x hx,Pi.one_apply,correction_const _ _ (Diff.dx_one _),one_smul]

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.Repair.twin
#print axioms JSP1045.Prym.Graph.CechPair.initial
