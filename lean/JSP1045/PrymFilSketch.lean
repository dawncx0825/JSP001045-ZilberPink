import JSP1045.PrymFilPieces
import JSP1045.PrymDivMeasureAnti
import JSP1045.PrymRelayAxial
import JSP1045.PrymFocusLimit
import JSP1045.PrymFilNodeLimit





/-! The column chosen over the face by the common logarithmic change
has unit samples whenever its periods pass the lifted path tests. -/
noncomputable section
set_option maxHeartbeats 390000
namespace JSP1045.Prym.Graph
open Matrix Function Filter _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups IteratedPeriods MumfordTate.Spec
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric Transport
open Lattice.Chart FlagGeneration.CurveDetection Disk Disk.Coordinates Generic
open scoped unitInterval Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
local notation "𝓕" => 𝓝[>] (0:ℝ)

variable [Current] {S : Hall} {α n : Type} [Fintype α] [Fintype n] [DecidableEq n]
    {B : FreeBase (hallChart S) α} [Fintype B.ι] {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} {L : LogChange B V R}
    {o : Hom L.J B.Y.H} (h : L.Focus o) {s : L.J.Mark}
    (a : MarkedRay B.star.U.H (Bank.basicEdge B.toCurveInduction o h.2.1) (L.J.loc s).toRingHom)
    {A : Type} [CommRing A] [IsDomain A] {i : A →+* B.star.U.A}
    {v : n → Rx i} {D : n → L.J.A}

theorem unit_of_chosen (good : V.Good) (P : Matrix n n ℚ) (sq : P * P = 0)
    (tr : (V.tr _ _ a.inertia).val = 1 + P.map ρ)
    (ax : Bank.Axial (b := B.toCurveInduction) (x := L.J.loc s) a)
    (chosen : ChosenColumn R i o v D)
    {j : ℝ → I} (hj : Tendsto j 𝓕 (𝓝[>] (0:I)))
    (log : ∀ᶠ ε in 𝓕, a.ray.z (j ε) = Bank.radial (ε^2))
    (t : ℝ → Rx i →+* ℂ) (ht : ∀ᶠ ε in 𝓕, (t ε).comp (incl i) = B.star.U.H.eval (a.lift (j ε)))
    {l : Type} (rel : (n → ℚ) → (l → ℚ) → Prop) (fixed : (l → ℚ) → Prop)
    (read : let f := fun ε => (V.P (a.lift (j ε))).val *ᵥ (t ε ∘ v)
      (∀ k, Neck.Slow (fun ε => f ε k)) ∧
      ∀ y : n → ℂ,
      Tendsto (fun ε => f ε + Bank.radial (ε^2) • (P.map η *ᵥ f ε)) 𝓕 (𝓝 y) →
      (∀ k, ∃ m : ℂ → ℂ, MeromorphicAt m 0 ∧ ∀ᶠ ε : ℝ in 𝓕,
        (P.map η *ᵥ f ε) k = m ((ε:ℂ)^2)) →
      ∃ (x : n → ℚ) (w : l → ℚ), y = η ∘ x ∧ x ≠ 0 ∧ P *ᵥ x = 0 ∧
        x ∈ P.mulVecLin.range ∧ rel x w ∧ w ≠ 0 ∧ fixed w) :
    ∃ (x : n → ℚ) (w : l → ℚ),
      AtUnit R (Bank.basicArc (b := B.toCurveInduction) h.1 a) D P x ∧
      x ≠ 0 ∧ x ∈ P.mulVecLin.range ∧ rel x w ∧ w ≠ 0 ∧ fixed w := by
  obtain ⟨u,d,q⟩ := chosen
  obtain ⟨y,_,ey⟩ := h.lift (L.J.loc s)
  have nz : o.pt (L.J.loc s) R.L.a ≠ 0 := by
    rw [← ey]
    exact (L.unit.map y.toRingHom).ne_zero
  have eq : ∀ᶠ ε in 𝓕, wet B.toCurveInduction (a.lift (j ε)) =
      axis B.toCurveInduction (o.pt (L.J.loc s)) ((ε:ℂ)^2) := by
    filter_upwards [hj.eventually ax.1,log,self_mem_nhdsWithin] with ε ew el pos
    rw [ew,el,Bank.radial_eq (pow_pos (show 0 < ε from pos) _),Complex.ofReal_pow]
  have value := (q s).2 _ t eq ht
  exact unit_column R (Bank.basicArc (b := B.toCurveInduction) h.1 a) good nz P sq
    (by rw [Bank.basic_inertia]; exact tr) ax.1 (u := u) (d := d) D (q s).1 hj log _
    value read.1 rel fixed read.2

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.unit_of_chosen
end




/-! Reassemble the arithmetic and filtered equations from a single set of readings. -/
noncomputable section
set_option maxHeartbeats 390000
namespace JSP1045.Prym.Graph
open Matrix Function Filter _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups IteratedPeriods MumfordTate.Spec
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric Transport
open Lattice.Chart FlagGeneration.CurveDetection Disk Disk.Coordinates Generic
open scoped unitInterval Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
local notation "𝓕" => 𝓝[>] (0:ℝ)

variable [Current] {S : Hall} {α n : Type} [Fintype α] [Fintype n] [DecidableEq n]
    {B : FreeBase (hallChart S) α} [Fintype B.ι] {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} {L : LogChange B V R}
    {o : Hom L.J B.Y.H} (h : L.Focus o) {s : L.J.Mark}
    (a : MarkedRay B.star.U.H (Bank.basicEdge B.toCurveInduction o h.2.1) (L.J.loc s).toRingHom)
    {A : Type} [CommRing A] [IsDomain A] {i : A →+* B.star.U.A}
    {d l : Type} [Fintype d] [Fintype l] [DecidableEq l]
    {M : Panel 2 L.J l}
    {v : d → n → Rx i} {v₀ : n → Rx i}
    {D₀ : Matrix n d L.J.A} {w₀ : n → L.J.A}

set_option quotPrecheck false
local notation "arc" => Bank.basicArc (b := B.toCurveInduction) h.1 a

theorem of_rows (good : V.Good) (wt : V.w = 1) (grade : ∀ u, 0 ≤ V.grade u ∧ V.grade u ≤ 1)
    (P : Matrix n n ℚ) (sq : P * P = 0)
    (tr : (V.tr _ _ a.inertia).val = 1 + P.map ρ)
    (ax : Bank.Axial (b := B.toCurveInduction) (x := L.J.loc s) a)
    (chosen : ∀ k, ChosenColumn R i o (v k) (D₀.col k))
    (one : ChosenColumn R i o v₀ w₀)
    {j : ℝ → I} (hj : Tendsto j 𝓕 (𝓝[>] (0:I)))
    (log : ∀ᶠ ε in 𝓕, a.ray.z (j ε) = Bank.radial (ε^2))
    (t : ℝ → Rx i →+* ℂ) (ht : ∀ᶠ ε in 𝓕, (t ε).comp (incl i) = B.star.U.H.eval (a.lift (j ε)))
    {D : Matrix n d L.J.A} {E : Matrix l d L.J.A} (W : Matrix l d ℂ)
    {q : ℂ} (hq : q ≠ 0)
    (d_eq : D.map (L.J.eval s) = q • D₀.map (L.J.eval s))
    (e_eq : E.map (L.J.eval s) = q • W)
    (onto : Submodule.span ℂ (Set.range W.col) = ⊤)
    (tall : Set d)
    (flags : (M.fiber s).F 1 ≤ Submodule.span ℂ ((fun u => (M.P s).val *ᵥ W.col u) '' tall))
    (upper : ∀ u ∈ tall, ∀ᶠ ε in 𝓕,
      (V.P (a.lift (j ε))).val *ᵥ (t ε ∘ v u) ∈ V.flag (a.lift (j ε)) 1)
    {G : (n → ℚ) → (l → ℚ) → Prop} {fixed : (l → ℚ) → Prop}
    (read : RowData P G fixed
      (fun u ε => (V.P (a.lift (j ε))).val *ᵥ (t ε ∘ v u))
      (fun u => (M.P s).val *ᵥ W.col u)
      (fun ε => (V.P (a.lift (j ε))).val *ᵥ (t ε ∘ v₀))) :
    (∃ x w, AtUnit R arc w₀ P x ∧ x ≠ 0 ∧ x ∈ P.mulVecLin.range ∧ G x w ∧ w ≠ 0 ∧ fixed w) ∧
    ∀ {k : Type} [Fintype k] [DecidableEq k] (I₀ : Matrix n k ℚ) (J₀ : Matrix l k ℚ),
      Certified V arc M P I₀ J₀ G → Sketch R arc M D E I₀ J₀ := by
  refine ⟨unit_of_chosen h a good P sq tr ax one hj log t ht G fixed
    ⟨read.unit_slow,fun z z₁ z₂ => read.point z ⟨z₁,z₂⟩⟩,?_⟩
  intro k inst dec I₀ J₀ cert
  obtain ⟨y,_,ey⟩ := h.lift (L.J.loc s)
  have nz : o.pt (L.J.loc s) R.L.a ≠ 0 := by
    rw [← ey]
    exact (L.unit.map y.toRingHom).ne_zero
  refine cert.row_sketch (R := R) good wt grade nz D E tall (D₀.map (L.J.eval s)) W q hq d_eq e_eq onto flags ?_
  intro N C nil lim x
  have eq : ∀ᶠ ε in 𝓕, wet B.toCurveInduction (a.lift (j ε)) =
      axis B.toCurveInduction (o.pt (L.J.loc s)) ((ε:ℂ)^2) := by
    filter_upwards [hj.eventually ax.1,log,self_mem_nhdsWithin] with ε ew el pos
    rw [ew,el,Bank.radial_eq (pow_pos (show 0 < ε from pos) _),Complex.ofReal_pow]
  let f := fun u ε => (V.P (a.lift (j ε))).val *ᵥ (t ε ∘ v u)
  have tr' : (V.tr _ _ (arc).inertia).val = 1 + P.map ρ := by rw [Bank.basic_inertia]; exact tr
  have pass (u : d) : ResultAt P (f u) (x u) ∧
      (u ∈ tall → (D₀.map (L.J.eval s)).col u ∈ standardFiltration V.grade 1) := by
    obtain ⟨r,b,k⟩ := chosen u
    have ev := (k s).2 _ t eq ht
    obtain ⟨limit,hi⟩ := observed R arc good nz P sq tr' lim nil (u := r) (d := b)
      ((D₀.map (L.J.eval s)).col u) (k s).1 hj log (f u) ev (read.slow u)
    have mer := meromorphic_axis R arc (v := (D₀.map (L.J.eval s)).col u) good nz P sq tr' ax.1
      hj log (f u) ev
    exact ⟨⟨limit,mer⟩,fun hu => hi (upper u hu)⟩
  refine ⟨fun u => ⟨read.open_read I₀ J₀ cert.point.mono cert.columns u _ (pass u).1,(pass u).2⟩,?_⟩
  intro t eq
  exact read.deleted x (fun u => (pass u).1) _ ((cert.columns _ _).mpr ⟨t,rfl,eq⟩)

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.of_rows
end


/-! Reduction to period tests at a single generic marking, using the same unit column throughout. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory SFT Function Set Matrix
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open Central Near MarkedSmoothing HallTile Lattice.Chart
local notation "L₂" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L₂

namespace Star
open Filter _root_.Topology

def Linked [Current] [StiffGeometry] : Prop :=
  ∀ {K T V J : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {M' : Moving (completed F.Z) (unmarked (completed F.Z)) N (Sp.pt F.a.J.a.toRingHom)}
    {G : Family (K := F.a.J) M'} {e : Pass V G.a.J} (A : Star G e) (he : e.Principal)
    (g : Pass T A.S) (u : Pass J F.a.J) (p : Pass T J)
    (dim : ∀ x, X.U.π.rdim x = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))

    {E : F.Split} {D : F.CompleteSplit}
    {P : WholeCover (A.smoothing he).W (A.smoothing he).u (A.smoothing he).C}
    {D' : (A.smoothing he).CompactSplit}
    {Y : P.Face (A.smoothing he).m.transverse.sr D' (A.narrow g).ψ}
    {j : Cart (Sp.map (u.comp p).ψ) Y.Z F.Z.bar}
    {o : Common j D F.m.transverse.sr Y.E ((A.smoothing he).m.transverse.sr.pull Y.b.hom)}
    (R : F.Landing D E (A.smoothing he) P (A.narrow g) (u.comp p) Y j o)
    (E₀ : (A.smoothing he).Split)
    (c : SFT.Cart (Sp.map A.C.star.loc.ψ) (A.smoothing he).cov.curve P.curve)
    (hc : c.Comm c (A.smoothing he).cov.flip P.flip)
    {m n l : Type} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
    [Fintype n] [DecidableEq n] 
    {B : ArithmeticSystem 2 A.C.star.U.H m}
    (M₀ : AntiMarking (A.smoothing he).cov.curve (A.smoothing he).cov.flip B)
    {W : SNC J.A} {D₁ : SchFT J.A} {i : D₁ ⟶ W.U}
    {r : Cart (Sp.map u.ψ) W.U F.Z.U}
    {t : Cart (Sp.map u.ψ) D₁ (nodes (X := F.Z.U) E F.regular)}
    (ht : t.Comm r i (glue E F.regular))
    {Q : Panel 2 J l} {k : Marking J l (Cell.pair i) 1}

    {dQ : Module.Basis l J.A ((Cell.pair i).HN 1)}
    (fr : k.DefinesPeriodFrame dQ Q)
    {S : Hall} {α : Type} [Fintype α] {b : FreeBase (hallChart S) α}
    {R₁ : Coeff b.star.U.H n} {model : Model b.toCurveInduction R₁}
    {L : LogChange b R₁ model} {o' : Hom L.J b.Y.H} (focus : L.Focus o')
    (j₀ : Pass S T)
    {X' : SchFT b.star.U.A} {σ : X' ⟶ X'}
    (M₁ : AntiMarking X' σ R₁.toArithmeticSystem)
    (d : Hom b.Y.H A.C.Y.H) (v : Pass b.star.U.H A.C.star.U.H)
    (a : Cart (Sp.map v.ψ) X' (A.smoothing he).cov.curve)
    (time : d.ψ A.C.t = b.t) (comm : A.C.star.loc.comp v.toHom = d.comp b.star.loc)
    (base : d.comp o' = (A.narrow g).comp (j₀.comp L.u).toHom)
    {d₀ : Type} [Fintype d₀] (D₀ : Matrix n d₀ L.J.A) (D₁' : Matrix l d₀ L.J.A)

    [Smooth X'.π] [IsProjective X'.π]
    (hk : a.Comm a σ (A.smoothing he).cov.flip)
    (atAll : ∀ (s : L.J.Mark)
      (r' : MarkedRay b.star.U.H (Bank.basicEdge b.toCurveInduction o' focus.2.1) (L.J.loc s).toRingHom),
      at_mark (b := b.toCurveInduction) L.u A he g p j₀ Q.toArithmeticSystem M₀ M₁
        d v a time comm base focus.1 (A.open_observation he g u p R E₀ c M₀ ht (k := k)) s r')
    (scalars : ∀ y : A.sourceRay he g ((j₀.comp L.u).lift L.J.zero),
      ∀ᶠ q in 𝓝 (1 : L.J.Anchor), ∃ t : L₂,
        (B.tr _ _ (y.up y ((j₀.comp L.u).sendLift L.J.zero L.J.zero q))).val *
          ((B.tr _ _ y.inertia)⁻¹.val - 1) =
          t • ((B.tr _ _ y.inertia)⁻¹.val - 1))
    (w₀ : n → L.J.A)
    (tests : A.ColumnTests he g u p R E₀ c M₀ ht (k := k)
      focus j₀ M₁ d v a time comm base D₀ D₁' Q w₀),
    A.AnalyticTests he g u p R E₀ c M₀ ht (k := k) focus j₀ M₁ d v a time comm base D₀ D₁' Q

theorem analytic_tests_of_columns [Current] [StiffGeometry] : Linked := by
  intro K T V J I X z N M F M' G e A he g u p dim pc E D P D' Y j o R E₀ c hc
    m n l fm dm fl dl fn dn B M₀ W D₁ i r t ht Q k dQ fr S α fa b R₁ model L o'
    focus j₀ X' σ M₁ d v a time comm base d₀ fd D₀ D₁' sm proj hk atAll scalars w₀ tests
  have generic_unit (s : L.J.Mark) (hs : Function.Injective (L.J.eval s))
      (r' : MarkedRay b.star.U.H (Bank.basicEdge b.toCurveInduction o' focus.2.1) (L.J.loc s).toRingHom)
      (ax : Bank.Axial (b := b.toCurveInduction) (x := L.J.loc s) r') :
      ∃ N y, Graph.AtUnit model (Bank.basicArc focus.1 r') w₀ N y := by
    let vals := A.matched_at (F := F) (G := G) (b := b.toCurveInduction)
      (Q := Q.toArithmeticSystem) (R₁ := R₁.toArithmeticSystem)
      he g u p dim pc R E₀ c hc M₀ ht (k := k) L.u j₀ M₁ d v a time comm base focus.1 s r' (atAll s r')
    let C := vals.choose
    let P₀ := vals.choose_spec.choose
    have dat := vals.choose_spec.choose_spec
    have pt := (tests s hs r' ax C P₀ dat.1 dat.2.1 dat.2.2.1 dat.2.2.2.1 dat.2.2.2.2.1).1
    exact ⟨P₀,pt.choose,pt.choose_spec.choose_spec.1⟩
  intro s hs r' ax dest C P₀ bij co eq hi mt H q I₀ J₀ cert
  have e := tests s hs r' ax C P₀ bij co eq hi mt
  refine ⟨e.2 q I₀ J₀ cert,?_⟩
  exact unit_at_zero u p E dim ht fr focus j₀ P₀ H w₀ s r'
    (fun a₀ sq eq₀ => Bank.scalar_relay (b := A.C.toCurveInduction) (c := b.toCurveInduction)
      (A.narrow_zero he g) focus.2.1 (j₀.comp L.u) d v time comm base a₀
      R₁ M₁ M₀ a hk P₀ sq eq₀ (scalars _)) eq e.1 generic_unit

end Star
end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.Star.analytic_tests_of_columns
end
