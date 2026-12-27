import JSP1045.MarkIntegral
import JSP1045.MarkWeightCoordinates
import JSP1045.MarkFiber
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Panels

/-! Integral arithmetic transport together with all the Hodge filtrations
of a smooth open variety with varying marked sections. The generic weight
comparison theorem for arbitrary cell complexes is not needed in degree one. -/
noncomputable section
namespace JSP1045.BettiFrame.Family

open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Cell Groups Matrix Module Geo
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems

variable [Geo.Mixed] {A : Type} [CommRing A] {X : Cell (SchFT A)}
  {n : Type} [Fintype n] [DecidableEq n] {i : ℤ}

theorem fits_basis [MumfordTate.FrameMixed] (t : A →+* ℂ)
    (b : Basis n ℚ (X.HB (Sp.pt t) ℚ i)) : ∃ M, FitsMHS _ b M := by
  let e := hol_pt_comp (RingHom.id_comp t)
  let g := (X.isCart_bc _).pullBEquiv ℚ i e
  obtain ⟨c,hc,h⟩ := fiberFits (X.isCart_bc _) e (b.map g)
  have eq : c = b := by
    apply DFunLike.ext
    intro j
    exact g.injective (h j)
  exact ⟨_,eq ▸ hc⟩

variable {H : Hall} {Y : Cell (SchFT H.A)}

omit [Geo.Mixed] in
theorem fits_shift {l : Type} [Fintype l] [DecidableEq l] {x y : H.Pt} (e : x = y)
    {b : Basis n ℚ (Y.HB (H.seat x) ℚ i)}
    {c : Basis l ℚ (Y.HB (H.seat y) ℚ i)} {M : MHS n} {N : MHS l} {U : Matrix l n ℚ}
    (hb : FitsMHS _ b M) (hc : FitsMHS _ c N)
    (h : Expresses U (fun j => Marking.remark e (b j)) c) :
    M.IsHom N (U.map (algebraMap ℚ ℂ)) := by
  subst y
  let f := Y.bc (Sp.map x.toRingHom)
  let p := hol_pt_comp (RingHom.id_comp x.toRingHom)
  have hM := hb (.id ℂ) f p (Y.isCart_bc _)
  have hN := hc (.id ℂ) f p (Y.isCart_bc _)
  have hmul (v : n → ℂ) : PeriodBounds.GeometricFamilies.betti c (U.map (algebraMap ℚ ℂ) *ᵥ v) = PeriodBounds.GeometricFamilies.betti b v := by
    exact ((h.mapₛₗ (Y.coeffB (H.seat x) i (algebraMap ℚ ℂ))).mulVec v).symm
  refine ⟨fun _σ g => Matrix.ext fun _ _ => g _,?_,?_⟩
  · intro w
    rw [hM.1 w,hN.1 w]
    rintro _ ⟨v,hv,rfl⟩
    rw [Submodule.mem_comap, Matrix.mulVecLin_apply, LinearMap.comp_apply, hmul]
    exact hv
  · intro w
    rw [hM.2 w,hN.2 w]
    rintro _ ⟨v,hv,rfl⟩
    rw [Submodule.mem_comap, Matrix.mulVecLin_apply, LinearMap.comp_apply, hmul]
    exact hv

theorem fits_pull {Z : Cell (SchFT A)} {l : Type} [Fintype l] [DecidableEq l]
    (t : A →+* ℂ) (f : Z ⟶ X)
    {b : Basis n ℚ (X.HB (Sp.pt t) ℚ i)}
    {c : Basis l ℚ (Z.HB (Sp.pt t) ℚ i)} {M : MHS n} {N : MHS l} {U : Matrix l n ℚ}
    (hb : FitsMHS _ b M) (hc : FitsMHS _ c N)
    (h : Expresses U (pullB (Sp.pt t) ℚ i f ∘ b) c) :
    M.IsHom N (U.map (algebraMap ℚ ℂ)) := by
  let p := hol_pt_comp (RingHom.id_comp t)
  have hM := hb (.id ℂ) (X.bc _) p (X.isCart_bc _)
  have hN := hc (.id ℂ) (Z.bc _) p (Z.isCart_bc _)
  refine ⟨fun _σ g => Matrix.ext fun _ _ => g _,?_,?_⟩
  · intro w
    rw [hM.1 w,hN.1 w]
    rintro _ ⟨v,hv,rfl⟩
    rw [Submodule.mem_comap, Matrix.mulVecLin_apply, LinearMap.comp_apply,
      betti_eq_of_expresses h, ← (Along.comm_bc (Sp.map t) f).pullB ℂ i p]
    exact pullB_mem_W _ hv
  · intro w
    rw [hM.2 w,hN.2 w]
    rintro _ ⟨v,hv,rfl⟩
    rw [Submodule.mem_comap, Matrix.mulVecLin_apply, LinearMap.comp_apply,
      betti_eq_of_expresses h, ← (Along.comm_bc (Sp.map t) f).pullB ℂ i p]
    exact pullB_mem_F _ hv

variable [BettiMarkingLaws]

theorem relative_weight_flat (P : SNC H.A)
    {D : SchFT H.A} [Smooth D.π] [IsProjective D.π] (j : D ⟶ P.U)
    (hj : Compatible (pair j)) (m : Marking H n (pair j) 1)
    (s t : H.Mark) {M N : MHS n}
    (hs : FitsMHS _ (m.b s) M) (ht : FitsMHS _ (m.b t) N) : M.W = N.W := by
  have hU := Compatible.single P
  have hB := Compatible.single (SnPair.compact P.bar)
  obtain ⟨_,c,-⟩ := BettiMarkingLaws.lattice H (BettiMarkingLaws.solid hU) 1
  obtain ⟨_,d,-⟩ := BettiMarkingLaws.lattice H (BettiMarkingLaws.solid hB) 1
  obtain ⟨U,hU'⟩ := pull_flat hj hU m c (inCone (singleMap j))
  obtain ⟨V,hV⟩ := pull_flat hB hU d c (singleMap P.j)
  funext w
  ext v
  exact (weight_coordinates P j (H.loc s).toRingHom (hU' s) (hV s) hs w v).trans
    (weight_coordinates P j (H.loc t).toRingHom (hU' t) (hV t) ht w v).symm

theorem rail_of_marking [MumfordTate.FrameMixed] (P : SNC H.A) {I : Type} [Finite I]
    (u : I → (SFT.base (Sp H.A) ⟶ P.U)) (m : Marking H n (P.U.markCell u) 1)
    (hm : m.Lattice) (p : ℕ) [Fact p.Prime] :
    ∃ R : HodgeSystem p H n, m.DefinesRail R ∧ R.Integral ∧ R.BettiIntegral := by
  obtain ⟨R,hR,-⟩ := BettiMarkingLaws.rod p (BettiMarkingLaws.solid (compatible P u)) m
  obtain ⟨iR,bR⟩ := BettiMarkingLaws.integral hR hm
  have : IsProjective (SFT.markObj (Sp H.A) I).π := marks_projective I
  choose M hM using fun s => fits_basis (H.loc s).toRingHom (m.b s)
  exact ⟨⟨R,M,fun s t => relative_weight_flat P (SFT.markMap u) (compatible P u) m s t (hM s) (hM t),
    fun s t e => fits_shift e (hM s) (hM t) ⟨hR.shift s t e⟩⟩, ⟨hR,hM⟩, iR,bR⟩

/-- All primes use the same integral marking. The arithmetic system carries
the actual Hodge structures of all geometric fibers. -/
theorem marked_rail [MumfordTate.FrameMixed] (P : SNC H.A) {I : Type} [Finite I]
    (u : I → (SFT.base (Sp H.A) ⟶ P.U)) :
    ∃ (r : ℕ) (m : Marking H (Fin r) (P.U.markCell u) 1), m.Lattice ∧
      ∀ p : ℕ, ∀ [Fact p.Prime], ∃ R : HodgeSystem p H (Fin r),
        m.DefinesRail R ∧ R.Integral ∧ R.BettiIntegral := by
  obtain ⟨r,m,hm⟩ := BettiMarkingLaws.lattice H (BettiMarkingLaws.solid (compatible P u)) 1
  exact ⟨r,m,hm,rail_of_marking P u m hm⟩

end JSP1045.BettiFrame.Family
#print axioms JSP1045.BettiFrame.Family.marked_rail

