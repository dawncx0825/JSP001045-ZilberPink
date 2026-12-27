import JSP1045.PanelGrowth
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology.Periods
import OAI.NumberTheory.Transcendence.Lefschetz.StiffGeometryProof
import OAI.NumberTheory.Transcendence.Lefschetz.CellProofs

/- 
SPDX-License-Identifier: Apache-2.0
The stiffness arguments below adapt OpenAI/math (OpenAI and contributors),
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/
OAI/NumberTheory/Transcendence/PeriodBounds/GeometricFamilies/Marking/
Realization.lean and Naturality.lean. Only topological transport is used.
-/

/-! Growth for relative cohomology in a family, using the long exact
sequence in transported rational bases. -/
noncomputable section
namespace JSP1045.PanelGrowth

open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink.Coefficients

variable {H : Hall} {n m k : Type} [Fintype n] [Fintype m] [Fintype k]

theorem coordinates {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module ℚ A] [Module ℚ B] [Module ℚ C] {f : A →ₗ[ℚ] B} {g : B →ₗ[ℚ] C}
    {a : Basis n ℚ A} {b : Basis m ℚ B} {c : Basis k ℚ C}
    {U : Matrix m n ℚ} {V : Matrix k m ℚ}
    (h : Function.Exact f g) (hf : Expresses U (f ∘ a) b) (hg : Expresses V (g ∘ b) c) :
    Function.Exact U.mulVec V.mulVec := by
  have af (x : n → ℚ) : f (Fintype.linearCombination ℚ a x) =
      Fintype.linearCombination ℚ b (U *ᵥ x) := by
    simpa only [Fintype.linearCombination_apply,map_sum,map_smul,Function.comp_apply]
      using hf.mulVec x
  have bg (x : m → ℚ) : g (Fintype.linearCombination ℚ b x) =
      Fintype.linearCombination ℚ c (V *ᵥ x) := by
    simpa only [Fintype.linearCombination_apply,map_sum,map_smul,Function.comp_apply]
      using hg.mulVec x
  intro y
  rw [← c.formsBasis.bijective_linearCombination.injective.eq_iff, ← bg,map_zero,h]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨v,rfl⟩ := a.formsBasis.bijective_linearCombination.surjective x
    exact ⟨v,b.formsBasis.bijective_linearCombination.injective ((af v).symm.trans hx)⟩
  · rintro ⟨v,rfl⟩
    exact ⟨_,af v⟩

open Cell IteratedPeriods Groups
local notation "pt" s:arg => H.seat (H.loc s)

theorem stiff {A : Cell (SchFT H.A)} (h : Compatible A) : Etale.BettiStiff A := by
  let : Betti.StiffGeometry := @Betti.StiffGeometry.assemblyStep
    Betti.AnalyticMoves.assemblyStep Betti.StiffTopology.assemblyStep
  obtain ⟨D,⟨e⟩⟩ := h
  refine Stiff.of_iso (stiff_of_rigid fun j => ?_) e.symm
  change ((SFT.anOver _).obj (D.X j).U).Rigid _
  exact SFT.rigid_of_sncAt _ (D.X j).j
    (fun _ _ => (D.X j).snc.sncAt _) (fun p => ∀ i, ¬ p i) (D.X j).range

omit [Fintype n] in
theorem move {A : Cell (SchFT H.A)} {i : ℤ} (h : Etale.BettiStiff A)
    (p : Marking H n A i) {s t : H.Mark} (q : Path.Homotopic.Quotient s t) (j : n) :
    h.tr ℚ i (q.map (H.seat.comp H.loc)) (p.b s j) = p.b t j := by
  let L := H.seat.comp H.loc
  rw [Stiff.tr_map]
  induction q using Path.Homotopic.Quotient.ind with | mk q =>
  obtain ⟨x,hx⟩ := p.flat q.toContinuousMap j
  have eq u v (e : q u = v) :
      A.evB ℚ i (L.comp q.toContinuousMap) u (congrArg L e) x =
        p.b v j := by subst v; exact hx u
  rw [← eq _ _ q.source, ← eq _ _ q.target]
  exact (h.comp L).tr_path ℚ i q x

omit [Fintype n] in
theorem pull_flat {A B : Cell (SchFT H.A)} {i : ℤ}
    (ha : Compatible A) (hb : Compatible B) (p : Marking H n A i)
    (r : Marking H m B i) (f : B ⟶ A) :
    ∃ β : Matrix m n ℚ, ∀ s, Expresses β (pullB (pt s) ℚ i f ∘ p.b s) (r.b s) := by
  let β := (r.b H.zero).toMatrix (pullB (pt H.zero) ℚ i f ∘ p.b H.zero)
  have hβ : Expresses β (pullB (pt H.zero) ℚ i f ∘ p.b H.zero) (r.b H.zero) :=
    Expresses.basis ..
  refine ⟨β,fun s => ?_⟩
  let w : Path.Homotopic.Quotient H.zero s := .mk (PathConnectedSpace.somePath _ _)
  let t := w.map (H.seat.comp H.loc)
  apply (hβ.map ((stiff hb).tr ℚ i t).toLinearMap).congr _ (move (stiff hb) r w)
  intro j
  exact ((stiff hb).pullS_tr ℚ i (stiff ha) t f (p.b H.zero j)).symm.trans
    (congrArg (pullB (pt s) ℚ i f) (move (stiff ha) p w j))

variable {A B : Cell (SchFT H.A)} {i j : ℤ} {a : A ⟶ B}

private theorem delta_tr (ij : i + 1 = j)
    (ha : Etale.BettiStiff A) (hc : Etale.BettiStiff (cone a))
    {u v : (Sp H.A).pt ℂ} (q : Path.Homotopic.Quotient u v) (w) :
    hc.tr ℚ j q (δS _ ℚ a ij w) = δS _ ℚ a ij (ha.tr ℚ i q w) := by
  induction q with | mk q =>
    obtain ⟨z,rfl,-⟩ := ha.trPath_exists ℚ i q w
    rw [Stiff.tr_path,evS_def,evS_def,δS_natS,δS_natS]
    exact hc.tr_path ..

omit [Fintype n] in
theorem delta_flat (ha : Compatible A) (hc : Compatible (cone a))
    (p : Marking H n A i) (q : Marking H m (cone a) j) (ij : i + 1 = j) :
    ∃ β : Matrix m n ℚ, ∀ s, Expresses β (δB (pt s) ℚ a ij ∘ p.b s) (q.b s) := by
  let β := (q.b H.zero).toMatrix (δB (pt H.zero) ℚ a ij ∘ p.b H.zero)
  have hβ : Expresses β (δB (pt H.zero) ℚ a ij ∘ p.b H.zero) (q.b H.zero) :=
    Expresses.basis ..
  refine ⟨β,fun s => ?_⟩
  let w : Path.Homotopic.Quotient H.zero s := .mk (PathConnectedSpace.somePath _ _)
  let t := w.map (H.seat.comp H.loc)
  apply (hβ.map ((stiff hc).tr ℚ j t).toLinearMap).congr _ (move (stiff hc) q w)
  intro l
  exact (delta_tr ij (stiff ha) (stiff hc) t (p.b H.zero l)).trans
    (congrArg (δB (pt s) ℚ a ij) (move (stiff ha) p w l))

variable [DecidableEq n] [DecidableEq m] [DecidableEq k]
    {X : H.Mark → GL n ℂ} {Y : H.Mark → GL m ℂ} {Z : H.Mark → GL k ℂ}
    {p : Marking H n A i} {q : Marking H m (cone a) j} {r : Marking H k B j}
    {d : n → A.HN i} {e : Basis m H.A ((cone a).HN j)} {l : Basis k H.A (B.HN j)}

theorem relative [Geo.Comparison] (ha : Compatible A) (hb : Compatible B)
    (hc : Compatible (cone a)) (ij : i + 1 = j)
    (hp : ∀ s, FitsPeriod (pt s) (p.b s) d (X s))
    (hq : ∀ s, FitsPeriod (pt s) (q.b s) e (Y s))
    (hr : ∀ s, FitsPeriod (pt s) (r.b s) l (Z s))
    (hx : Upper (fun s => glDual (X s))) (hz : Upper (fun s => glDual (Z s))) (hy : Upper Y) :
    Moderate Y := by
  obtain ⟨U,hu⟩ := delta_flat ha hc p q ij
  obtain ⟨V,hv⟩ := pull_flat hc hb q r (inCone a)
  let D := e.toMatrix (coneδ (Geo.N H.A) a ij ∘ d)
  let E := l.toMatrix (pullN j (inCone a) ∘ e)
  have hd : Expresses D (coneδ (Geo.N H.A) a ij ∘ d) e := Expresses.basis ..
  have he : Expresses E (pullN j (inCone a) ∘ e) l := Expresses.basis ..
  have c (s) : (Y s).val * D.map (H.eval s) = U.map (algebraMap ℚ ℂ) * (X s).val :=
    FitsPeriod.square (s := H.eval s) (t := H.eval s) (hp s) (hq s) (hu s) hd
      (δB (pt s) ℂ a ij) (fun v => (δS_postS _ _ a (algebraMap ℚ ℂ).toAddMonoidHom ij v).symm)
      (period_delta a _ ij)
  have b (s) : (Z s).val * E.map (H.eval s) = V.map (algebraMap ℚ ℂ) * (Y s).val :=
    FitsPeriod.square (s := H.eval s) (t := H.eval s) (hq s) (hr s) (hv s) he
      (pullB (pt s) ℂ j (inCone a))
      (fun v => postS_pullS _ j (algebraMap ℚ ℂ).toAddMonoidHom (inCone a) v)
      (period_pull (inCone a) _)
  have ex : Function.Exact U.mulVec V.mulVec :=
    coordinates (exact_δS_pullS (SFT.anFunctor (pt H.zero)) ℚ a ij) (hu H.zero) (hv H.zero)
  intro S _ _ _ x c1 a1 b1 h1
  exact JSP1045.PanelGrowth.bounded (H := H) (X := X) (Y := Y) (Z := Z) ⟨U,D,c⟩ ⟨V,E,b⟩ ex @hx @hz @hy x c1 a1 b1 h1

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.relative
#print axioms JSP1045.PanelGrowth.pull_flat
