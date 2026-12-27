import JSP1045.PrymDivMeasureAnti
import JSP1045.PrymDivReadOpen
import JSP1045.PrymDivWrittenFlag
import JSP1045.PrymDivFormsFull
import JSP1045.PrymNodeLogChart




/-! Choose the normalization representative and the differential
on the smoothing together. Only columns in the designated first
step require a global regular one-form on the smoothing. -/
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 240000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Function TopologicalSpace
open OAI.NumberTheory.Transcendence Geo Cell LogFam
variable {K R : Type} [Field K] [CommRing R] (P : SNC K)
    {L : P.bar.X.Line} {V : Opens P.bar.X}
    {s h : P.bar.X.Raw} {ι : Type} [Fintype ι] {v : ι → P.bar.X.Raw}
    {X Y : SchFT R} {φ : K →+* R}
    (q : SFT.Cart (Sp.map φ) X P.bar)
    (t : R) (c : ι → R) (p : Y ⟶ X) (y : Y.X.Raw)

variable [IsNoetherianRing R] [CharZero K] [Smooth X.π] [Smooth Y.π]
    [IsAffine P.U.X] [LogSch.DivisorFacts] [HodgeComparison]

local notation "U" => leftOpen P

theorem write_relative
    (r : RootUniversal (q.hom.lineMap L)
      (movingDisc (X := X) (P := P) t c q.hom s h v) p.hom y)
    (dim : ∀ x, P.U.π.rdim x = 1)
    (rs : L.Reg s) (rh : (L^2).Reg h) (rv : ∀ i, (L^2).Reg (v i))
    (bd : ∀ x, x ∉ Set.range P.j.hom → ¬ IsUnit (s x))
    (cover : U ⊔ V = ⊤) (unit : ∀ x ∈ (U ⊓ V : Opens P.bar.X), IsUnit (s x))
    (ha : IsAffineOpen U) (hv : IsAffineOpen V) (hw : IsAffineOpen (U ⊓ V))
    {D : SchFT K} [IsAffine D.X] [Etale D.π] [IsProjective D.π]
    (j : D ⟶ P.U) [IsClosedImmersion j.hom]
    (σ : K →+* ℂ) (x : (pair j).HD 1) (flag : Prop)
    (hx : flag → x ∈ (pair j).FD 1 1) :
    ∃ (w : CechPair P U V) (E : Repaired w L s h v)
      (a : Written q t c p y E),
      pairForm j 1 (onOpen P w.left) 0 = x ∧ (flag → FromGlobal a.patch.realizedN) := by
  by_cases H : flag
  · obtain ⟨l,hl,e⟩ := relative_flag_represent P j σ x (hx H)
    obtain ⟨E,a,gl⟩ := write_flag q t c p y r dim rs rh rv bd cover unit hl
    exact ⟨logPair U V hl,E,a,e,fun _ => gl⟩
  obtain ⟨w,e⟩ := relative_represent P j dim ha hv hw σ x
  obtain ⟨E⟩ := w.prepared rs bd σ dim cover rh rv unit
  obtain ⟨a⟩ := write_class q t c p y E r dim rs rh rv cover unit
  exact ⟨w,E,a,e,fun h => (H h).elim⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.write_relative
end

noncomputable section
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Matrix Function Module SFT Filter _root_.Topology
open OAI.NumberTheory.Transcendence Betti Cell PeriodBounds GeometricFamilies MarkedSystems Geo
open OAI.AlgebraicGeometry.ZilberPink Coefficients
variable {J : Hall} {k : ℕ}
    {Y : SchFT J.A} {l : Y ⟶ Y} {V : Coeff J (Fin k)}
    {A : Type} [CommRing A] {σ : J.A →+* A} {W : SchFT A}
    (b : Cart (Sp.map σ) W Y) {N : AntiMarking Y l V.toArithmeticSystem}
    (z : (single W).HN 1) (v : Fin k → A)

def Measured (N : AntiMarking Y l V.toArithmeticSystem) : Prop :=
  ∀ (s : J.Mark) (t : A →+* ℂ)
    (ht : t.comp σ = J.eval s) (δ : W ⟶ W), b.Comm b δ l →
    (Cell.Along.singleCart b).pullB ℂ 1 (hol_pt_comp ht)
        (N.readC s ((V.P s).val *ᵥ (t ∘ v))) =
      (single W).periodN t 1 z -
        pullB (Sp.pt t) ℂ 1 (singleMap δ) ((single W).periodN t 1 z)
end JSP1045.Prym.Graph
end

/-! Select all columns before any path or complex embedding is fixed.
The last coordinate represents an anchor, and the remaining two
groups read the relative cohomology and the missing nodes. -/
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 265000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Function TopologicalSpace
open OAI.NumberTheory.Transcendence Geo Cell LogFam
variable {K R : Type} [Field K] [CommRing R] (P : SNC K)
    {L : P.bar.X.Line} {V : Opens P.bar.X}
    {s h : P.bar.X.Raw} {ι : Type} [Fintype ι] {v : ι → P.bar.X.Raw}
    {X Y : SchFT R} {φ : K →+* R}
    (q : SFT.Cart (Sp.map φ) X P.bar)
    (t : R) (c : ι → R) (p : Y ⟶ X) (y : Y.X.Raw)

variable [IsNoetherianRing R] [CharZero K] [Smooth X.π] [Smooth Y.π]
    [IsAffine P.U.X] [LogSch.DivisorFacts] [HodgeComparison]




open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients

variable {J : Hall} {k : ℕ} {Z : SchFT J.A} {δ : Z ⟶ Z} {B : Coeff J (Fin k)}
    {τ : J.A →+* R} (b : SFT.Cart (Sp.map τ) Y Z)
    (N : AntiMarking Z δ B.toArithmeticSystem)

structure Entry (w : CechPair P (leftOpen P) V) (L : P.bar.X.Line) (s h : P.bar.X.Raw)
    (v : ι → P.bar.X.Raw) where
  rel : Repaired w L s h v
  form : Written q t c p y rel
  vector : Fin k → R
  read : Measured (V := B) b form.patch.realizedN vector N

variable
    (r : RootUniversal (q.hom.lineMap L)
      (movingDisc (X := X) (P := P) t c q.hom s h v) p.hom y)
    (dim : ∀ x, P.U.π.rdim x = 1)
    (rs : L.Reg s) (rh : (L^2).Reg h) (rv : ∀ i, (L^2).Reg (v i))
    (bd : ∀ x, x ∉ Set.range P.j.hom → ¬ IsUnit (s x))
    (cover : (leftOpen P) ⊔ V = ⊤) (unit : ∀ x ∈ ((leftOpen P) ⊓ V : Opens P.bar.X), IsUnit (s x))
    (σ : K →+* ℂ)
    (measure : MeasuresAnti b B N)

include r dim rs rh rv bd cover unit σ measure in
theorem prepare_entry (w : CechPair P (leftOpen P) V) :
    Nonempty (Entry P q t c p y b N w L s h v) := by
  obtain ⟨E⟩ := w.prepared rs bd σ dim cover rh rv unit
  obtain ⟨a⟩ := write_class q t c p y E r dim rs rh rv cover unit
  obtain ⟨v,hv⟩ := measure a.patch.realizedN
  exact ⟨⟨E,a,v,hv⟩⟩

include r dim rs rh rv bd cover unit σ measure in
theorem prepare_entries (ha : IsAffineOpen (leftOpen P)) (hv : IsAffineOpen V)
    (hw : IsAffineOpen ((leftOpen P) ⊓ V))
    {D : SchFT K} [IsAffine D.X] [Etale D.π] [IsProjective D.π]
    (j : D ⟶ P.U) [IsClosedImmersion j.hom]
    {I : Type} (F : Set I) (z : I → (pair j).HD 1)
    (hz : ∀ i ∈ F, z i ∈ (pair j).FD 1 1) :
    ∃ (w : I → CechPair P (leftOpen P) V)
      (a : ∀ i, Entry P q t c p y b N (w i) L s h v),
      (∀ i, pairForm j 1 (onOpen P (w i).left) 0 = z i) ∧
      ∀ i ∈ F, FromGlobal (a i).form.patch.realizedN := by
  classical
  choose w e a ha' hf using fun i =>
    write_relative P q t c p y r dim rs rh rv bd cover unit ha hv hw j σ (z i) (i ∈ F) (hz i)
  choose val hval using fun i => measure (a i).patch.realizedN
  exact ⟨w,fun i => ⟨e i,a i,val i,hval i⟩,ha',hf⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.prepare_entry
#print axioms JSP1045.Prym.Graph.prepare_entries



