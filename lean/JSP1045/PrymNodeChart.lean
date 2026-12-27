import JSP1045.PrymNodeParams
import Mathlib.Topology.Homotopy.Product

/-! Use the second direction itself to trivialize the bundle. The
resulting open chart contains every node and detects all path classes. -/
noncomputable section
set_option maxHeartbeats 150000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory Set Scheme SFT Filter
open OAI.NumberTheory.Transcendence Betti Analytic
open PeriodBounds.MarkedSystems

lemma PathsOnto.square {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {p : C(A,B)} (h : PathsOnto p) : PathsOnto (p.prodMap p) := by
  intro x y γ
  obtain ⟨l,⟨L⟩⟩ := h x.1 y.1 (γ.map continuous_fst)
  obtain ⟨r,⟨R⟩⟩ := h x.2 y.2 (γ.map continuous_snd)
  exact ⟨l.prod r,⟨Path.Homotopic.prodHomotopy L R⟩⟩

variable {S : Scheme.{0}} {X : SFT S} {b : S.pt ℂ}
    {L : X.X.Line} {s c d : X.X.Raw}

abbrev patch (X : SFT S) (b : S.pt ℂ) (d : X.X.Raw) :=
  {y : X.pt b | y.val.eval d ≠ 0}

lemma patch_eq (hd : L.Reg d) :
    patch X b d = {y : X.pt b | y.val.support ∈ X.X.unitOpen d} := by
  ext y
  change y.val.eval d ≠ 0 ↔ y.val.support ∈ X.X.unitOpen d
  rw [hd.mem_unitOpen]
  exact (isUnit_iff_ne_zero.symm.trans (isUnit_map_iff y.val.evalOs _))

lemma patch_open (hd : L.Reg d) : IsOpen (patch X b d) := by
  rw [patch_eq hd]
  exact (X.X.unitOpen d).isOpen.preimage (pt.continuous_support.comp continuous_subtype_val)

lemma patch_paths [CManifold (X.pt b)] [ConnectedSpace (X.pt b)]
    (hd : L.Reg d) (a : patch X b d) : PathsOnto (subVal (patch X b d)) := by
  apply PathsOnto.large _ (patch_open hd)
  have ne : (patch X b d).Nonempty := ⟨_,a.property⟩
  rw [patch_eq hd] at ne ⊢
  have h (y : X.pt b) : HolAt (fun z : X.pt b => z.val) y := regAt_subtype_val
  exact HolLarge.scheme_preimage h (X.X.unitOpen d).isOpen
    (pt.dense_hol_preimage h (X.X.unitOpen d).isOpen ne)

lemma ratio_hol (hs : L.Reg s) (hd : L.Reg d) (x : patch X b d) :
    HolAt (fun y : patch X b d => y.val.val.eval s / y.val.val.eval d) x := by
  obtain ⟨v,hv⟩ := L.exists_frame' x.val.val.support
  have hs' := Scheme.RegAt.holAt_eval (x := x.val.val) (hv.frame_iff'.mp (hs _))
  have hd' := Scheme.RegAt.holAt_eval (x := x.val.val) (hv.frame_iff'.mp (hd _))
  have nz (y : X.X.pt ℂ) : y.eval (v⁻¹).val ≠ 0 := ((v⁻¹).isUnit.map y.eval).ne_zero
  have a := hs'.div hd' (by rw [map_mul];exact mul_ne_zero (nz _) x.property)
  have e : HolAt (fun y : X.X.pt ℂ => y.eval s / y.eval d) x.val.val := by
    apply a.congr (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [map_mul,map_mul,mul_div_mul_left _ _ (nz y)]
  exact (e.comp regAt_subtype_val).comp regAt_subtype_val

variable {K V : Hall} {g : Pass V (planeHall K)}
def ratioPlane (hs : L.Reg s) (hc : L.Reg c) (hd : L.Reg d) (t : Parameters g)
    (b : S.pt ℂ) : Plane (patch X b d) where
  w y := y.val.val.eval s / y.val.val.eval d
  c y := y.val.val.eval c / y.val.val.eval d
  d _ := 1
  good := t.good
  hw := ratio_hol hs hd
  hc := ratio_hol hc hd
  hd _ := regAt_const
  hg := t.hg
  base := t.base

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.PathsOnto.square
#print axioms JSP1045.Prym.NodeOrbit.patch_paths
#print axioms JSP1045.Prym.NodeOrbit.ratioPlane
