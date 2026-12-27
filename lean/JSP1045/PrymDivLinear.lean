import JSP1045.PrymLinear
import OAI.NumberTheory.Transcendence.Geo.Proj.Renders

/-! A base-point-free linear system containing every quadratic product
of embedding coordinates and the two specified sections. There is no
linear independence requirement on the parameters. -/
noncomputable section
set_option maxHeartbeats 72000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Limits Scheme
open OAI.NumberTheory.Transcendence LineBundle

variable {R : Type} [CommRing R] {X : Scheme.{0}} {L : X.Line} {s h : X.Raw}
    {π : X ⟶ Sp R}

structure BranchSystem (L : X.Line) (s h : X.Raw) (π : X ⟶ Sp R) where
  ι : Type
  [fin : Fintype ι]
  w : ι → X.Raw
  gen : (L^2).Generates w
  c : ι → R
  a : ι → R
  sq : π.linCombo c w = s^2
  aux : π.linCombo a w = h
  η : Type
  [ind : Finite η]
  b : η → X.Raw
  basisGen : L.Generates b
  embedding : IsImmersion (prod.lift π basisGen.hom)
  quadratics : ∀ j : Fin 2 → η, ∃ i, w i = ∏ r, b (j r)

attribute [instance] BranchSystem.fin BranchSystem.ind

lemma Transverse.linear (t : Transverse π L s h) : Nonempty (BranchSystem L s h π) := by
  classical
  obtain ⟨η,_,b,hb,i⟩ := isVeryAmple_iff.mp t.ample
  let := Fintype.ofFinite η
  let ι := Option (Option (Fin 2 → η))
  let w : ι → X.Raw := fun j => Option.elim j (s^2) (fun k => Option.elim k h (fun a => ∏ r, b (a r)))
  have gen : (L^2).Generates w := by
    constructor
    · rintro (_ | (_ | a))
      · exact t.sr.pow 2
      · exact t.hr
      · change (L^2).Reg (∏ r, b (a r))
        simpa using reg_prod (N := fun _ : Fin 2 => L) (I := Finset.univ)
          (fun r _ => hb.reg (a r))
    · intro x
      obtain ⟨j,hj⟩ := hb.exists_isUnit x
      refine ⟨some (some (fun _ => j)),?_⟩
      change IsUnit ((∏ _ : Fin 2, b j) x)
      simpa using hj.pow 2
  let d (i : ι) : ι → R := fun k => if i = k then 1 else 0
  have he (i : ι) : π.linCombo (d i) w = w i := by
    simp [Hom.linCombo,d,apply_ite,ite_mul]
    exact Fintype.sum_ite_eq i w
  exact ⟨⟨ι,w,gen,d none,d (some none),he _,he _,η,b,hb,i,
    fun j => ⟨some (some j),rfl⟩⟩⟩

namespace BranchSystem

variable (W : BranchSystem L s h π)

def pull {A : Type} [CommRing A] {Y : Scheme.{0}} {f : Y ⟶ Sp A}
    {g : Y ⟶ X} {u : R →+* A} (sq : IsPullback g f π (Sp.map u)) :
    BranchSystem (g.lineMap L) (g.rawMap s) (g.rawMap h) f where
  ι := W.ι
  w i := g.rawMap (W.w i)
  gen := by simpa using W.gen.pull g
  c := u ∘ W.c
  a := u ∘ W.a
  sq := by rw [← Hom.rawMap_linCombo _ _ _ _ _ _ sq.w,W.sq,map_pow]
  aux := by rw [← Hom.rawMap_linCombo _ _ _ _ _ _ sq.w,W.aux]
  η := W.η
  b i := g.rawMap (W.b i)
  basisGen := W.basisGen.pull g
  embedding := by
    rw [W.basisGen.pull_hom]
    exact MorphismProperty.of_isPullback (isPullback_prodLift_of_isPullback sq _) W.embedding
  quadratics j := by
    obtain ⟨i,hi⟩ := W.quadratics j
    exact ⟨i,by rw [hi,map_prod]⟩

lemma renders {k : Type} [Field k] {X : SchFT k} {L : X.X.Line} {s h : X.X.Raw}
    (W : BranchSystem L s h X.π) (u : X.X.Raw) (hu : ∀ x, IsUnit (u x)) :
    X.Renders (fun i => W.w i * u) := by
  classical
  let := Fintype.ofFinite W.η
  have := W.embedding
  exact (SFT.renders_quadratic (X := X) W.basisGen.hasCoords u hu).of_subfamily
    fun j => by
      obtain ⟨i,hi⟩ := W.quadratics j
      exact ⟨i,by rw [hi]⟩

end BranchSystem
end JSP1045.Prym
#print axioms JSP1045.Prym.Transverse.linear
#print axioms JSP1045.Prym.BranchSystem.renders
