import JSP1045.PrymDivGenericVector
import JSP1045.PrymDivColumn
import JSP1045.PrymDivProjectFormula
import JSP1045.PrymFocusSelect
import JSP1045.PrymDivGeneric
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology.Periods
import JSP1045.PrymDiskVertical

/-! Coordinates of generic de Rham columns in the logarithmic frame.
The original coefficient ring is the only ring on which evaluation
must be injective. -/
noncomputable section
set_option maxHeartbeats 200000
namespace JSP1045.Prym.Lattice.Chart.Model
open Matrix Function
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.ZilberPink
open PeriodBounds MarkedSystems Coefficients FlagGeneration.LogLattice Jacobi
open JSP1045.Prym.Graph.Generic
variable {S : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {b : CurveInduction S} {V : Coeff (H b) n} (M : Model b V)
    {A : Type} [CommRing A] [IsDomain A] (i : A →+* (H b).A)

theorem generic_column (inj : Injective i) {k : Type} [Fintype k]
    (D : Matrix n k (H b).A) (v : k → Rx i) :
    ∃ (u : n → b.Y.A) (d : b.Y.A), d ≠ 0 ∧
      ∀ (x : (H b).Mark) (j : Injective (((H b).eval x).comp i)),
        let σ := (H b).eval x
        let φ := σ.comp b.star.loc.ψ
        φ d ≠ 0 →
        M.period x *ᵥ ((φ d)⁻¹ • (φ ∘ u)) =
          ((V.P x).val * D.map σ) *ᵥ (evaluate i σ j ∘ v) := by
  let z := D.map (incl i) *ᵥ v
  obtain ⟨d,w,nd,r⟩ := vector i inj z
  obtain ⟨u,e,ne,h⟩ := M.denominator w d nd
  refine ⟨u,e,ne,?_⟩
  intro x j σ φ nz
  have eq := (r σ j).2
  have m : (D.map (incl i)).map (evaluate i σ j) = D.map σ := by
    ext l a
    exact evaluate_incl i σ j (D l a)
  rw [(h x nz).2,← eq,← mulVec_mulVec]
  have t : evaluate i σ j ∘ z = (D.map (incl i)).map (evaluate i σ j) *ᵥ (evaluate i σ j ∘ v) :=
    funext ((evaluate i σ j).map_mulVec (D.map (incl i)) v)
  rw [t,m]

end JSP1045.Prym.Lattice.Chart.Model
#print axioms JSP1045.Prym.Lattice.Chart.Model.generic_column
end

/-! Choose the log chart simultaneously for all generic de Rham
columns. The expressions computed on the central section are regular,
and equal the true limits whenever the period estimates hold. -/
noncomputable section
set_option maxHeartbeats 235000
namespace JSP1045.Prym.LogChange
open Matrix Function Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent Transport
open Lattice.Chart Disk JSP1045.Prym.Graph.Generic

variable {S : Hall} {α n k I : Type} [Fintype α] [Fintype n] [DecidableEq n]
    [Fintype k] [Fintype I] {B : FreeBase (hallChart S) α}
    {V : Coeff B.star.U.H n} (R : Model B.toCurveInduction V)
    {A : Type} [CommRing A] [IsDomain A] (i : A →+* B.star.U.A)
    (D : Matrix n k B.star.U.A) (v : I → k → Rx i)

theorem select_columns [Fintype B.ι] (c : B.Centered) (inj : Injective i) :
    ∃ (L : LogChange B V R) (j : Hom L.J B.Y.H)
      (M : Matrix n I L.J.A) (u : I → n → B.Y.A) (d : I → B.Y.A),
      L.Focus j ∧
      (∀ (a : I) (x : B.star.U.H.Mark) (h : Injective ((B.star.U.H.eval x).comp i)),
        let σ := B.star.U.H.eval x
        let φ := σ.comp B.star.loc.ψ
        φ (d a) ≠ 0 →
          R.period x *ᵥ ((φ (d a))⁻¹ • (φ ∘ u a)) =
            ((V.P x).val * D.map σ) *ᵥ (evaluate i σ h ∘ v a)) ∧
      ∀ (a : I) (x : L.J.Pt),
        let p := axis B.toCurveInduction (j.pt x)
        (∀ᶠ w : ℂ in 𝓝[≠] 0, p w (d a) ≠ 0) ∧
        ∀ l q, Tendsto (fun w => p w (u a l) / p w (d a)) (𝓝[≠] 0) (𝓝 q) →
          x (M l a) = q := by
  choose u d nd value using fun a => R.generic_column i inj D (v a)
  obtain ⟨L,j,h,sel⟩ := select R c d nd
  choose r hr using fun a l => sel a (u a l)
  refine ⟨L,j,Matrix.of (fun l a => r a l),u,d,h,value,fun a x => ?_⟩
  by_cases hI : Nonempty n
  · exact ⟨(hr a hI.some x).1,fun l => (hr a l x).2⟩
  · obtain ⟨_,h0⟩ := sel a 0
    exact ⟨(h0 x).1,fun l => False.elim (hI ⟨l⟩)⟩

end JSP1045.Prym.LogChange
#print axioms JSP1045.Prym.LogChange.select_columns
end

/-! Evaluate a generic column in a transported Betti frame. This
works over the localization of the punctured parameter ring, and
also over a field for the pointed open normalization. -/
noncomputable section
set_option maxHeartbeats 225000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Matrix Function Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems Geo
open JSP1045.BettiFrame.Family

variable {A B : Type} [CommRing A] [CommRing B] {i : ℤ}
    {n : Type} [Fintype n] [DecidableEq n]
    {X : Cell (SchFT A)} {Y : Cell (SchFT B)} {σ : A →+* B}
    {f : Cell.Along Y X (Sp.map σ)}
    {s : A →+* ℂ} {t : B →+* ℂ}

theorem column_measure [Geo.Comparison] (f : Cell.Along Y X (Sp.map σ))
    (b : Basis n ℚ (X.HB (Sp.pt s) ℚ i))
    {P : GL n ℂ} (d : n → X.HN i) (hp : FitsPeriod _ b d P)
    (e : (Sp.map σ).pt (Sp.pt t) = Sp.pt s) (v : n → B)
    (z : Y.HN i) (hv : z = ∑ j, v j • f.pullN i (d j)) :
    f.pullB ℂ i e (betti b (P.val *ᵥ (t ∘ v))) = Y.periodN t i z := by
  have h : (∑ j, t (v j) • X.periodN s i (d j)) = betti b (P.val *ᵥ (t ∘ v)) := by
    exact hp.expresses.mulVec (t ∘ v)
  rw [← h,hv,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,LinearMap.map_smulₛₗ,period_along _ e]

theorem measure_exists [Mixed] [LogFam.EvalFacts] [IsRegularRing B]
    {H : Hall} {Z : Cell (SchFT H.A)} {τ : H.A →+* B} {a : Cell.Along Y Z (Sp.map τ)}
    (c : a.IsCart) (h : Compatible Z)
    (d : Basis n H.A (Z.HN i)) (z : Y.HN i) :
    ∃ v : n → B, ∀ (s : H.A →+* ℂ) (t : B →+* ℂ)
      (e : (Sp.map τ).pt (Sp.pt t) = Sp.pt s)
      (b : Basis n ℚ (Z.HB (Sp.pt s) ℚ i)) (P : GL n ℂ), FitsPeriod _ b d P →
      a.pullB ℂ i e (betti b (P.val *ᵥ (t ∘ v))) = Y.periodN t i z := by
  obtain ⟨v,hv⟩ := generic_coordinates c h d z
  exact ⟨v,fun _ _ e b _ hp => column_measure a b d hp e v z hv⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.measure_exists
end

/-! At a regular point of the rechart the local flag equals the
original Hodge flag. This lets an algebraic holomorphic column pass
to the limit without any choice of splitting. -/
noncomputable section
set_option maxHeartbeats 155000
namespace JSP1045.Prym.Lattice.Chart.Model
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients HodgeMetric Transport
open Filter _root_.Topology Set Disk Disk.Coordinates MumfordTate.Spec IteratedPeriods
variable {S : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {b : CurveInduction S} {V : Coeff (H b) n} (M : Model b V)

theorem flag_limit {I : Type} {F : Filter I} [F.NeBot]
    {x : I → (H b).Mark} {d : I → n → ℂ} {v : n → ℂ}
    (grade : ℤ) (hv : Tendsto d F (𝓝 v))
    (ok : ∀ᶠ r in F, M.Valid (x r))
    (level : ∀ᶠ r in F, M.period (x r) *ᵥ d r ∈ V.flag (x r) grade)
    (C : Matrix n n ℂ) :
    C *ᵥ v ∈ (standardFiltration V.grade grade).map C.mulVecLin := by
  refine ⟨v,?_,rfl⟩
  apply (standardFiltration V.grade grade).closed_of_finiteDimensional.mem_of_tendsto hv
  filter_upwards [ok,level] with r h hr
  rw [M.local_flag h,← M.local_val h] at hr
  obtain ⟨w,hw,he⟩ := hr
  have e : w = d r := (mulVec_injective_iff_isUnit.mpr (M.localPeriod (x r)).isUnit) he
  exact e ▸ hw

end JSP1045.Prym.Lattice.Chart.Model
#print axioms JSP1045.Prym.Lattice.Chart.Model.flag_limit
end

