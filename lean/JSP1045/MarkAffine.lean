import JSP1045.MarkSpecialization
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ResReader
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTate
import OAI.NumberTheory.Transcendence.Groups.RSys.MixedClosure
import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Affine

/-! Pointwise affine realization of the marked one-motive. The smooth
affine source can be chosen over the field of definition of the point.
The integer Tate twist is recorded in both filtrations. -/
noncomputable section
namespace JSP1045.BettiFrame

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open Cell MumfordTate PeriodRelations.Premeasurement

variable {k : Type} [Field k] {s : k →+* ℂ}
    {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

local notation "σ" => RingHom.id ℂ

/-- Forget a common Tate twist on the two sides of the affine realization. -/
theorem farm_source [CharZero k] (harvest : Harvest) {Y : GSys s n} (hy : IsNori s Y) :
    ∃ (F : Farm s) (l : ℕ) (b : (single F.A).BBasis s F.d (Fin l)) (t : ℤ),
      Y.Subquotient (((single F.A).gsys s F.d b).tateTwist (GSys.tate s) t) := by
  obtain ⟨a,F,l,b,-,-,h⟩ := (harvest s Y hy).exists
  refine ⟨F,l,b,(F.r : ℤ) + -a,?_⟩
  have h' := h.tateTwist (GSys.tate s) (-a)
  rwa [RSys.tateTwist_tateTwist_neg, ← RSys.tateTwist_add] at h'

variable [ArchTateTheory]

theorem hodge_restrict {Y : GSys s m} {M : MHS m} (h : Y.HasMHS (hodgeGauge s) M) :
    (Y.restrict ⊤ (Gauge.res s (RingHom.id_comp s))).HasMHS (hodgeGauge σ) M where
  act t := by rw [RSys.restrict_T, res_hodgeGauge, h.act]
  defined _ := GSys.defined_top _

/-- The MHS of a twisted cell expressed in the original Betti basis. -/
theorem twisted_cell {X : Cell (SchFT k)} {i : ℤ} (b : X.BBasis s i m) (t : ℤ) :
    ∃ M : MHS m, ((X.gsys s i b).tateTwist (GSys.tate s) t).HasMHS (hodgeGauge s) M ∧
      (∀ w, M.W w = (Frames.ofB b).W (w + 2*t)) ∧
      (∀ p, M.F p = (Frames.ofB b).F (p+t)) := by
  obtain ⟨M,h⟩ := (Frames.ofB b).gsys_hasMHS.isMHS.tateTwist gauge_tateAction t
  refine ⟨M,h,fun w => ?_,fun p => ?_⟩
  · rw [← h.W_eq, gauge_tateAction.tateTwist_W, (Frames.ofB b).gsys_W]
  · rw [← h.F_eq, gauge_tateAction.tateTwist_F, (Frames.ofB b).gsys_F]

variable [Geo.Mixed] [Resolution] [Geo.Extraction]
    {G : AGp (Sp ℂ)} (d : G.SemiData) {H : AGp (Sp k)} (D : H.SemiData)
    (a : AGp.Cart (Sp.map s) G H) (y : H.ratPt) {u : LieG G}

include D in
/-- Generic marked cells have the asserted affine realization in every
complex embedding, including when the two sections coincide. -/
theorem marked_affine_over [CharZero k] (harvest : Harvest) (hu : G.exp q u = a.liftRat y) :
    ∃ (F : Farm s) (l : ℕ) (b : (single F.A).BBasis s F.d (Fin l)) (t : ℤ)
      (M : MHS (Fin l)), ((data d).homology.markedMHS u).Subquotient M ∧
      (∀ w, M.W w = (Frames.ofB b).W (w + 2*t)) ∧
      (∀ p, M.F p = (Frames.ofB b).F (p+t)) := by
  let C := (marked D y).cell
  obtain ⟨m,⟨r⟩⟩ := C.exists_frames s 1
  have hy : IsNori s (C.gsys s 1 r.b).dual := .dual (Cell.isNori_gsys s r.b)
  obtain ⟨F,l,b,t,h⟩ := farm_source harvest hy
  obtain ⟨M,hM,hW,hF⟩ := twisted_cell b t
  exact ⟨F,l,b,t,M,specialize_subquotient d D a y r.b (hodge_restrict hM) h hu,hW,hF⟩

/-- The pointwise top-degree affine realization, with the smoothness,
dimension and affineness of the source explicit. -/
theorem marked_affine (harvest : Harvest) (u : LieG G) :
    ∃ (A : SchFT ℂ) (r l : ℕ) (b : (single A).BBasis σ r (Fin l)) (t : ℤ)
      (M : MHS (Fin l)), Smooth A.π ∧ IsAffine A.X ∧ (∀ z, A.π.rdim z = r) ∧
      ((data d).homology.markedMHS u).Subquotient M ∧
      (∀ w, M.W w = (Frames.ofB b).W (w + 2*t)) ∧
      (∀ p, M.F p = (Frames.ofB b).F (p+t)) := by
  have hu : G.exp q u = G.exp q u := rfl
  obtain ⟨F,l,b,t,h⟩ := farm_source harvest (cellSys_nori d hu)
  obtain ⟨M,hM,hW,hF⟩ := twisted_cell b t
  exact ⟨F.A,F.d,l,b,t,M,(F.X.openImm F.U).smooth_π,F.affine,
    fun z => ((F.X.openImm F.U).rdim_π z).trans (F.dim _),
    fromSubquotient d hu hM h,hW,hF⟩

end JSP1045.BettiFrame

#print axioms JSP1045.BettiFrame.marked_affine_over
#print axioms JSP1045.BettiFrame.marked_affine
