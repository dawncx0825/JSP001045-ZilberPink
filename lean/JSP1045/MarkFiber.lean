import JSP1045.MarkSpread

/-! The spread model carries the same Hodge filtrations for every cartesian
presentation of the chosen complex fiber. We compare via the common complex
fiber as in OAI.NumberTheory.Transcendence.IteratedPeriods.FrameComparison. -/
noncomputable section
namespace JSP1045.BettiFrame

open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Module Cell Groups Geo
open PeriodBounds.GeometricFamilies

variable {A : Type} [CommRing A] {X : Cell (SchFT A)}
  {x : (Sp A).pt ℂ} {k : Type} [Field k] {s : k →+* ℂ}
  {t : A →+* k} {Y : Cell (SchFT k)} {f : Along Y X (Sp.map t)}
  {n : Type} [Fintype n] [DecidableEq n] {i : ℤ}

local notation "σ" => RingHom.id ℂ

private theorem idPt (x : (Sp A).pt ℂ) : x.hom.pt (Sp.pt σ) = x :=
  Scheme.pt.ext (by rw [Scheme.pt.hom_pt, Sp.hom_pt, Sp.map_id, Category.id_comp])

variable [Geo.Mixed]

private theorem sameFiber (c : f.IsCart) (p : (Sp.map t).pt (Sp.pt s) = x)
    (i j : ℤ) (v : X.HB x ℂ i) :
    (f.pullB ℂ i p v ∈ Y.W s ℂ i j ↔
      (X.bc x.hom).pullB ℂ i (idPt x) v ∈ (X.bch x.hom).W σ ℂ i j) ∧
    (f.pullB ℂ i p v ∈ Y.F s i j ↔
      (X.bc x.hom).pullB ℂ i (idPt x) v ∈ (X.bch x.hom).F σ i j) := by
  have e : Sp.map s ≫ Sp.map t = x.hom := by rw [← p, Scheme.pt.hom_pt, Sp.hom_pt]
  let g := c.lift (X.bc x.hom) (Sp.map s) e
  let q := hol_pt_comp (RingHom.id_comp s)
  have h := g.mapsHodge_pullB i (RingHom.id_comp s)
  have hinj := ((c.isCart_lift (X.isCart_bc _) _ e).bijective_pullB ℂ i q).injective
  rw [← h.strictW_inj (Y.isOpposed ..) ((X.bch x.hom).isOpposed ..) hinj j,
      ← h.strictF_inj (Y.isOpposed ..) ((X.bch x.hom).isOpposed ..) hinj j,
      Submodule.mem_comap, Submodule.mem_comap,
      ← Along.pullB_comp' ℂ i q p _ e, c.lift_comp']
  exact ⟨Iff.rfl,Iff.rfl⟩

variable [MumfordTate.FrameMixed]

theorem fiberFits (c : f.IsCart) (p : (Sp.map t).pt (Sp.pt s) = x)
    (b : Y.BBasis s i n) :
    ∃ B : Basis n ℚ (X.HB x ℚ i), FitsMHS x B (Frames.ofB b).mhs ∧
      ∀ j, f.pullB ℚ i p (B j) = b j := by
  let e := c.pullBEquiv ℚ i p
  let B := b.map e.symm
  have hb (j) : f.pullB ℚ i p (B j) = b j := e.apply_symm_apply (b j)
  refine ⟨B,?_,hb⟩
  intro K _ r t' Z g q hg
  have hc (j) : (Frames.ofB b).bc j = f.pullB ℂ i p (X.castB x i ℚ ℂ (B j)) := by
    have h := f.coeffB_pullB i p (algebraMap ℚ ℂ) (B j)
    rw [hb] at h
    exact h
  have he (v : n → ℂ) : (Frames.ofB b).B v = f.pullB ℂ i p (PeriodBounds.GeometricFamilies.betti B v) := by
    change _ = f.pullB ℂ i p (∑ j, v j • X.castB x i ℚ ℂ (B j))
    simp only [Frames.B_apply, hc, map_sum, map_smul]
  constructor
  · intro w
    ext v
    rw [Frames.mhs_W, Frames.mem_W, he]
    exact (sameFiber c p i w _).1.trans (sameFiber hg q i w _).1.symm
  · intro j
    ext v
    rw [Frames.mhs_F, Frames.mem_F, he]
    exact (sameFiber c p i j _).2.trans (sameFiber hg q i j _).2.symm

omit [MumfordTate.FrameMixed] in
/-- At a given complex point the ambient source descends to a finite-type
rational model. Its rational Betti marking reads the untwisted MHS in all
cartesian presentations of that fiber. -/
theorem spread_marked [MumfordTate.ArchTateTheory] [Resolution] [Geo.Extraction]
    (harvest : PeriodRelations.Premeasurement.Harvest) {G : AGp (Sp ℂ)}
    (d : G.SemiData) (u : LieG G) (coeff : Finset ℂ) :
    ∃ (A : Subalgebra ℚ ℂ) (_ : Algebra.FiniteType ℚ A) (Q : SNC A)
      (r l : ℕ) (B : Basis (Fin l) ℚ ((single Q.U).HB (Sp.pt A.val.toRingHom) ℚ r))
      (t : ℤ) (N M : MHS (Fin l)),
      (∀ a ∈ coeff, a ∈ A) ∧ Source (.single Q.U) ∧ IsAffine Q.U.X ∧
      (∀ z, Q.U.π.rdim z = r) ∧ FitsMHS (Sp.pt A.val.toRingHom) B N ∧
      (∀ w, M.W w = N.W (w + 2*t)) ∧ (∀ p, M.F p = N.F (p+t)) ∧
      ((data d).homology.markedMHS u).Subquotient M := by
  have hu : G.exp q u = G.exp q u := rfl
  obtain ⟨F,l,b,t,h⟩ := farm_source harvest (cellSys_nori d hu)
  obtain ⟨M,hM,hW,hF⟩ := twisted_cell b t
  obtain ⟨A,ha,Q,coeffA,hQ,hA,hd,⟨c⟩⟩ := spread_farm F coeff
  obtain ⟨B,hB,-⟩ := fiberFits (Along.isCart_singleCart c)
    (hol_pt_comp (RingHom.id_comp A.val.toRingHom)) b
  exact ⟨A,ha,Q,F.d,l,B,t,(Frames.ofB b).mhs,M,coeffA,hQ,hA,hd,hB,hW,hF,
    fromSubquotient d hu hM h⟩

end JSP1045.BettiFrame
#print axioms JSP1045.BettiFrame.fiberFits

#print axioms JSP1045.BettiFrame.spread_marked
