import JSP1045.PrymDivTargets

/-! A finite projective embedding and its polynomial sections. The
embedding is fixed before choosing the branch polynomials. -/
noncomputable section
set_option maxHeartbeats 78000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Limits Scheme Set
open OAI.NumberTheory.Transcendence SFT

variable {R A : Type} [CommRing R] [CommRing A] {X : SchFT R} {Y : SchFT A}
    {ι : Type} {φ : R →+* A}

structure Embedding (X : SchFT R) (ι : Type) where
  L : X.X.Line
  a : ι → X.X.Raw
  gen : L.Generates a
  closed : IsImmersion (prod.lift X.π gen.hom)

namespace Embedding

lemma exists_finite (X : SchFT R) [IsProjective X.π] :
    ∃ (ι : Type), Finite ι ∧ Nonempty (Embedding X ι) := by
  obtain ⟨L,hL⟩ := IsProjective.exists_isVeryAmple X.π
  obtain ⟨ι,f,a,g,i⟩ := LineBundle.isVeryAmple_iff.mp hL
  exact ⟨ι,f,⟨⟨L,a,g,i⟩⟩⟩

variable (D : Embedding X ι)

def pull (C : Cart (Sp.map φ) Y X) : Embedding Y ι where
  L := C.hom.lineMap D.L
  a i := C.hom.rawMap (D.a i)
  gen := D.gen.pull C.hom
  closed := by
    rw [D.gen.pull_hom]
    exact MorphismProperty.of_isPullback
      (isPullback_prodLift_of_isPullback C.pb D.gen.hom) D.closed

lemma ample [Finite ι] : D.L.IsVeryAmple X.π :=
  LineBundle.isVeryAmple_iff.mpr ⟨ι,inferInstance,D.a,D.gen,D.closed⟩

def eval (P : MvPolynomial ι R) : X.X.Raw := X.π.polyRaw D.a P

lemma reg {n : ℕ} {P : MvPolynomial ι R} (hp : P.IsHomogeneous n) :
    (D.L^n).Reg (D.eval P) :=
  X.π.reg_polyRaw hp D.gen.reg

lemma pull_eval (C : Cart (Sp.map φ) Y X) (P : MvPolynomial ι R) :
    (D.pull C).eval (MvPolynomial.map φ P) = C.hom.rawMap (D.eval P) := by
  rw [eval,eval,Hom.rawMap_polyRaw,Hom.polyRaw_map,C.over]
  rfl

def success (n : ℕ) (P Q : MvPolynomial ι R) (B : Set X.X) : Prop :=
  Transverse X.π (D.L^n) (D.eval P) (D.eval Q) ∧
    ∀ x ∈ B, ¬ IsUnit (D.eval P x)

lemma success_pull {n : ℕ} {P Q : MvPolynomial ι R} {B : Set X.X}
    (C : Cart (Sp.map φ) Y X) (h : D.success n P Q B) :
    (D.pull C).success n (MvPolynomial.map φ P) (MvPolynomial.map φ Q) (C.hom ⁻¹' B) := by
  rw [success,D.pull_eval,D.pull_eval]
  have a := h.1.pull C.pb
  rw [map_pow] at a
  exact ⟨a,fun x hx => mt (C.hom.isUnit_rawMap _ x).mp (h.2 _ hx)⟩

variable {k : Type} [Field k] [IsAlgClosed k] {J : Type} [Finite J]

theorem generic [Finite ι] (Q : SNC k) (z : J → (SFT.base (Sp k) ⟶ Q.U))
    (D : Embedding Q.bar ι) (hd : ∀ x, Q.U.π.rdim x = 1) (N : ℕ) :
    ∃ (n : ℕ) (P H : MvPolynomial ι k), N ≤ n ∧ 0 < n ∧
      P.IsHomogeneous n ∧ H.IsHomogeneous (n*2) ∧ D.success n P H (targets Q z) := by
  have := D.closed
  let B := (fun p : Q.bar.ratPt => p.val.support) ⁻¹' targets Q z
  have hf := targets_finite Q z hd
  have hb : B.Finite := hf.preimage Q.bar.support_injective.injOn
  let n := 2 * B.ncard + N + 1
  obtain ⟨P,H,hP,hH,tr,hb'⟩ := two_poly (X := Q.bar) D.gen
    (compact_rdim Q hd) D.ample hb (n := n) (by dsimp [n];omega)
  refine ⟨n,P,H,by dsimp [n];omega,by dsimp [n];omega,hP,hH,tr,?_⟩
  intro x hx
  obtain ⟨p,rfl⟩ := split_finite_closed (X := Q.bar) hf (targets_closed Q z) x hx
  exact hb' p hx

end Embedding
end JSP1045.Prym
#print axioms JSP1045.Prym.Embedding.generic
