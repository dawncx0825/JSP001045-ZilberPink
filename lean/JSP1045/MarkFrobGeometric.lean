import JSP1045.MarkFrobShift
import JSP1045.MarkFrobOpen

/-! An unmarked test formulated directly on geometric fibers. No
marking, Betti basis, matrix, tensor, or MHS enters the hypothesis. -/
noncomputable section
set_option maxHeartbeats 36000
namespace JSP1045.FrobWeight

open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems
  IteratedPeriods IteratedPeriods.Etale Deep Arith.Local
open PeriodRelations.EffectivePlaces

variable {S : Scheme.{0}} {x : S.GeomPt} {X Y : SFT S}
    {p : ℕ} [Fact p.Prime] {q : ℕ} {j : X ⟶ Y} {g : EtEmbedding x x}

/-- On the proper fiber, purity in degree one. On the open fiber,
the action on the quotient by the image of the proper fiber is q. -/
def FiberTest (j : X ⟶ Y) (g : EtEmbedding x x) (q : ℕ) : Prop :=
  ∃ (A B : SFT x.idx.sp) (a : SFT.Cart x.hom A X) (b : SFT.Cart x.hom B Y) (v : A ⟶ B),
    a.Comm b v j ∧ PureAction q 1 (action b g 2 1) ∧
    Shift q (Et.pullQ 2 1 v.hom) (action a g 2 1)

variable {H : Hall} {P : SNC H.A} {s : H.Mark}

def GeometricTest (P : SNC H.A) : Prop :=
  ∀ (s : H.Mark) (E : IntermediateField ℚ ℂ), FiniteDimensional ℚ E →
    ∀ h : ∀ x, H.loc s x ∈ E, ∃ (σ : ℂ ≃ₐ[E] ℂ) (q : ℕ),
    let g := H.carrier (x := H.loc s) (y := H.loc s) σ.toAlgHom.toRingHom
      (fun x => σ.commutes ⟨_,h x⟩)
    1 < q ∧ ‖stdEmbInt 2 (H.chi 2 g.path).val‖ ^ 2 = (q:ℝ) ^ (-2 : ℤ) ∧
      FiberTest P.j g q

private lemma rod [BettiMarkingLaws] (H : Hall) {X : Cell (SchFT H.A)} (h : Compatible X) :
    ∃ (n : ℕ) (b : Marking H (Fin n) X 1) (R : ArithmeticSystem 2 H (Fin n)),
      b.DefinesArithmeticTransport R := by
  have z := BettiMarkingLaws.solid h
  obtain ⟨n,b,_⟩ := BettiMarkingLaws.lattice H z 1
  obtain ⟨R,t,_⟩ := BettiMarkingLaws.rod 2 z b
  exact ⟨n,b,R,t⟩

theorem GeometricTest.openTest (h : GeometricTest P) : OpenTest P := by
  let := MarkArtin.laws
  let := MarkArtin.maps
  obtain ⟨m,c,U,hc⟩ := rod H (Compatible.single P)
  obtain ⟨r,d,B,hd⟩ := rod H (Compatible.single (SnPair.compact P.bar))
  intro s E fd mem
  obtain ⟨σ,q,hq,χ,A,Y,a,b,v,comm,pur,shift⟩ := h s E fd mem
  let g := H.carrier (x := H.loc s) (y := H.loc s) σ.toAlgHom.toRingHom
      (fun x => σ.commutes ⟨_,mem x⟩)
  let u := (c.b s).toMatrix (pullB (H.seat (H.loc s)) ℚ 1 (singleMap P.j) ∘ d.b s)
  have hu : Expresses u (pullB (H.seat (H.loc s)) ℚ 1 (singleMap P.j) ∘ d.b s) (c.b s) :=
    Expresses.basis ..
  exact ⟨σ,q,hq,χ,m,r,c,d,U,B,u,hc,hd,hu,pure_matrix b hd g pur,
    shift_loop (singleRoutes comm) hc hu g.path (boundary_single comm g hc.ready shift)⟩

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.GeometricTest.openTest
