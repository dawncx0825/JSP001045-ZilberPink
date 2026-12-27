import JSP1045.PrymNodeHall

/-! The moving section on an arbitrary two-parameter chart. A single
principal open can contain the entire zero section of the chart. -/
noncomputable section
set_option maxHeartbeats 126000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory Set Scheme SFT
open OAI.NumberTheory.Transcendence

variable {R A : Type} [CommRing R] [CommRing A]

open PrimeSpectrum in
lemma principal_around {e : A →+* R} (he : Function.Surjective e)
    {U : (Sp A).Opens} (hu : range (Sp.map e) ⊆ U) :
    ∃ b : A, e b = 1 ∧ ∀ (B : Type) (_ : CommRing B) (u : A →+* B),
      IsUnit (u b) → range (Sp.map u) ⊆ U := by
  obtain ⟨I,hI⟩ := (isClosed_iff_zeroLocus_ideal _).mp
    (show IsClosed ((↑U : Set (Sp A))ᶜ) from U.isOpen.isClosed_compl)
  have h : I ⊔ RingHom.ker e = ⊤ := by
    rw [← zeroLocus_empty_iff_eq_top,zeroLocus_sup,← hI,← range_comap_of_surjective _ e he]
    exact eq_empty_iff_forall_notMem.mpr fun _ hv => hv.1 (hu hv.2)
  obtain ⟨b,hb,a,ha,eq⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp h)
  refine ⟨b,?_,?_⟩
  · have q := congrArg e eq
    rw [map_add,RingHom.mem_ker.mp ha,add_zero,map_one] at q
    exact q
  rintro B _ u ub _ ⟨x,rfl⟩
  by_contra hn
  have hx : comap u x ∈ zeroLocus I := hI ▸ (show comap u x ∈ (↑U : Set (Sp A))ᶜ from hn)
  have mem : u b ∈ x.asIdeal := (mem_zeroLocus _ _).mp hx hb
  exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ mem ub)

namespace Moving

variable {I : Type} {X : SNC R} {z : I → (base (Sp R) ⟶ X.U)} {N : ℕ}
    {b : (Sp R).pt ℂ} (M : Moving X z N b) {Y : SchFT A} {f : R →+* A}

def pencil (f : R →+* A) (p q : A) : MvPolynomial M.m.ι A :=
  MvPolynomial.map f M.m.P + MvPolynomial.map f M.c * MvPolynomial.C p +
    MvPolynomial.map f M.d * MvPolynomial.C q

lemma homogeneous (f : R →+* A) (p q : A) :
    (M.pencil f p q).IsHomogeneous M.m.n :=
  ((M.m.hp.map f).add ((M.hc.map f).mul (MvPolynomial.isHomogeneous_C ..))).add
    ((M.hd.map f).mul (MvPolynomial.isHomogeneous_C ..))

lemma evaluate (r : Cart (Sp.map f) Y X.bar) (p q : A) :
    (M.m.D.pull r).eval (M.pencil f p q) =
      r.hom.rawMap M.m.s + r.hom.rawMap (M.m.D.eval M.c) * Y.π.spCoord p +
      r.hom.rawMap (M.m.D.eval M.d) * Y.π.spCoord q := by
  rw [pencil,MarkedPolynomial.s,← Embedding.pull_eval,← Embedding.pull_eval,← Embedding.pull_eval]
  simp only [Embedding.eval,map_add,map_mul,
    Scheme.Hom.polyRaw_C]

lemma fixed (r : Cart (Sp.map f) Y X.bar) (p q : A) (x : Y.X)
    (hx : r.hom x ∉ range X.j.hom) :
    ¬ IsUnit ((M.m.D.pull r).eval (M.pencil f p q) x) := by
  rw [M.evaluate]
  have van (a : X.bar.X.Raw) (ha : ¬ IsUnit (a (r.hom x))) :
      ¬ IsUnit (r.hom.rawMap a x) := mt (r.hom.isUnit_rawMap _ _).mp ha
  exact IsLocalRing.nonunits_add (IsLocalRing.nonunits_add (van _ (M.m.boundary _ hx))
    (fun hu => van _ (M.bc _ hx) (isUnit_of_mul_isUnit_left hu)))
    (fun hu => van _ (M.bd _ hx) (isUnit_of_mul_isUnit_left hu))

end Moving
end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.principal_around
#print axioms JSP1045.Prym.NodeOrbit.Moving.fixed
