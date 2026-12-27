import JSP1045.PrymNodeChange

/-! Transfer the open condition on all ordered pairs to the complex
fiber of the original curve. -/
noncomputable section
set_option maxHeartbeats 120000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory Scheme Set SFT
open OAI.NumberTheory.Transcendence

variable {S T : Scheme.{0}} {X : SFT S} {Y : SFT T} {s c d : X.X.Raw}
    {B : Set X.X} {b : S.pt ℂ} {a : T.pt ℂ}

def fiberZeros (X : SFT S) (b : S.pt ℂ) (s : X.X.Raw) (B : Set X.X) : Set (X.pt b) :=
  {p | p.val.support ∉ B ∧ ¬ IsUnit (s p.val.support)}

structure FiberSep (X : SFT S) (b : S.pt ℂ) (s c d : X.X.Raw) (B : Set X.X) : Prop where
  den (p) : p ∈ fiberZeros X b s B → p.val.eval d ≠ 0
  sep (p) : p ∈ fiberZeros X b s B → ∀ q ∈ fiberZeros X b s B, p ≠ q →
    p.val.eval c * q.val.eval d - p.val.eval d * q.val.eval c ≠ 0

lemma FiberSep.pull {f : T ⟶ S} (H : FiberSep X b s c d B)
    (r : Cart f Y X) (e : f.pt a = b) :
    FiberSep Y a (r.hom.rawMap s) (r.hom.rawMap c) (r.hom.rawMap d) (r.hom ⁻¹' B) := by
  have val (p) : (r.ptEquiv' e p).val = r.hom.pt p.val := rfl
  have mem (p) (hp : p ∈ fiberZeros Y a (r.hom.rawMap s) (r.hom ⁻¹' B)) :
      r.ptEquiv' e p ∈ fiberZeros X b s B := ⟨hp.1,mt (r.hom.isUnit_rawMap _ _).mpr hp.2⟩
  constructor
  · intro p hp
    rw [← pt.eval_pt,← val]
    exact H.den _ (mem p hp)
  · intro p hp q hq ne
    simp only [← pt.eval_pt,← val]
    exact H.sep _ (mem p hp) _ (mem q hq) ((r.ptEquiv' e).injective.ne ne)

variable {R : Type} [CommRing R] {Z : SchFT R} {W : SchFT ℂ} {φ : R →+* ℂ}
    {u v w : Z.X.Raw} {A : Set Z.X}

lemma fiber_down (r : Cart (Sp.map φ) W Z)
    (H : Separates W (r.hom.rawMap u) (r.hom.rawMap v) (r.hom.rawMap w) (r.hom ⁻¹' A)) :
    FiberSep Z (Sp.pt φ) u v w A := by
  have mem (p : W.ratPt) (hp : r.ratEquiv p ∈ fiberZeros Z (Sp.pt φ) u A) :
      p ∈ interiorZeros W (r.hom.rawMap u) (r.hom ⁻¹' A) :=
    ⟨hp.1,mt (r.hom.isUnit_rawMap _ _).mp hp.2⟩
  constructor
  · intro p hp
    obtain ⟨y,rfl⟩ := r.ratEquiv.surjective p
    rw [Cart.ratEquiv_val,pt.eval_pt]
    exact H.den _ (mem y hp)
  · intro p hp q hq ne
    obtain ⟨y,rfl⟩ := r.ratEquiv.surjective p
    obtain ⟨z,rfl⟩ := r.ratEquiv.surjective q
    simp only [Cart.ratEquiv_val,pt.eval_pt]
    exact H.sep _ (mem y hp) _ (mem z hq) (fun e => ne (congrArg r.ratEquiv e))

lemma boundary_down (X : SNC R) {L : X.bar.X.Line} {s : X.bar.X.Raw}
    (hs : L.Reg s) (inj : Function.Injective φ)
    (van : ∀ x ∈ (X.bar.cart (Sp.map φ)).hom ⁻¹' (range X.j.hom)ᶜ,
      ¬ IsUnit ((X.bar.cart (Sp.map φ)).hom.rawMap s x)) :
    ∀ x ∈ (range X.j.hom)ᶜ, ¬ IsUnit (s x) := by
  let z := fun i : Fin 0 => i.elim0 (α := base (Sp R) ⟶ X.U)
  have eq : targets X z = (range X.j.hom)ᶜ := by simp [targets]
  rw [← eq] at van ⊢
  exact targets_extend X z (dense_field inj) hs van

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.FiberSep.pull
#print axioms JSP1045.Prym.NodeOrbit.fiber_down
#print axioms JSP1045.Prym.NodeOrbit.boundary_down
