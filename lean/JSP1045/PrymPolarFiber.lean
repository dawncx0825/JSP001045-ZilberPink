/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, OpenAI and contributors, commit
25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/Transcendence/PeriodBounds/GeometricFamilies/Polarization/Global.lean
Use the single-cell Hodge gauge over the given intermediate field.
-/
import JSP1045.PrymPolarFrame
import JSP1045.PrymCompact
import OAI.NumberTheory.Transcendence.Groups.RSys.Polarization
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodPull
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Frames

noncomputable section
namespace JSP1045.Prym.Polar
open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence Cell MumfordTate Groups PeriodBounds.GeometricFamilies
  PeriodBounds.MarkedSystems BettiFrame
attribute [local instance] inputComparison inputFrame
  Effective.EffQE.assemblyStep Effective.DNF.assemblyStepQE Geo.SATopology.assemblyStep
  Betti.AnRegular.assemblyStep Cell.HBFinite.assemblyStep

variable {p : ℕ} [Fact p.Prime] {H : Hall}
  {n l : Type} [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l]

def data (V : Panel p H n) (x : H.Mark) (K : IntermediateField ℚ ℂ) : RSys K HT n :=
  ⟨(V.P x)⁻¹,(V.fiber x).action⟩

variable {V : Panel p H n} {W : Panel p H l}

theorem map (x : H.Mark) (K : IntermediateField ℚ ℂ)
    (h : ∀ r, H.eval x r ∈ K) (f : W.Map V) :
    (data W x K).IsHom (data V x K) (f.β.map (algebraMap ℚ ℂ)) := by
  refine ⟨(MHS.isHom_iff.mp (f.morph x)).1, ?_, (MHS.isHom_iff.mp (f.morph x)).2⟩
  have e : (data W x K).dR (data V x K) (f.β.map (algebraMap ℚ ℂ)) = f.dR.map (H.eval x) :=
    (RSys.dR_eq_iff ..).mpr (msq_inv (f.comm x).symm)
  rw [e]
  exact isRationalPoint_matrix_iff.mpr fun _ _ => isRationalPoint_iff_mem.mpr (h _)

variable {X : SchFT H.A} [Smooth X.π] [IsProjective X.π] {i : ℤ}
    {m : Marking H n (single X) i} {d : Basis n H.A ((single X).HN i)}

theorem fiber (frame : m.DefinesPeriodFrame d V) (x : H.Mark)
    (K : IntermediateField ℚ ℂ) (h : ∀ r, H.eval x r ∈ K) :
    (data V x K).Polarizable weilParam ((archTate K).linePow (-i)) := by
  let σ := (H.eval x).codRestrict K h
  let t := algebraMap K ℂ
  have e : (Sp.map σ).pt (Sp.pt t) = H.seat (H.loc x) := Geo.hol_pt_comp rfl
  let c := X.cart (Sp.map σ)
  have : Smooth (X.baseChange (Sp.map σ)).π :=
    MorphismProperty.of_isPullback (P := @Smooth) c.pb inferInstance
  have : IsProjective (X.baseChange (Sp.map σ)).π := IsProjective.of_isPullback c.pb inferInstance
  have hc := Along.isCart_singleCart c
  obtain ⟨r,hb,-,eq⟩ := FitsPeriod.exists_frames (frame.period x) hc e
  have eq' := FitsMHS.frames (frame.mhs x) hc e r hb
  have ae : data V x K = r.arch K := by
    unfold data
    rw [eq,eq',inv_inv,r.mhs_action]
    rfl
  rw [ae]
  exact polar_frame _ _ r (.val)

theorem sub (frame : m.DefinesPeriodFrame d V) (f : W.Map V) (inj : f.Mono) (x : H.Mark)
    (K : IntermediateField ℚ ℂ) (h : ∀ r, H.eval x r ∈ K) :
    (data W x K).Polarizable weilParam ((archTate K).linePow (-i)) :=
  RSys.Polarizable.of_mono (fiber frame x K h) (map x K h f) ((f.β.injective_mulVec_map_iff _).mpr inj)

end JSP1045.Prym.Polar
#print axioms JSP1045.Prym.Polar.sub
