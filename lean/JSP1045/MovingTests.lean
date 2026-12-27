import JSP1045.ProbeSquare
import JSP1045.PieceTests

/-! From a moving system of continuous relative paths to a system of
tests for a marked comparison matrix. -/
noncomputable section
namespace JSP1045.PanelGrowth

open Set _root_.Topology Filter Matrix AlgebraicGeometry CategoryTheory Module
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo Cell Betti
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi.GrowthData

variable {H : Hall} {V : Set H.Pt} {n : Type} {X D : SchFT H.A} {f : D ⟶ X}
    {m : ℕ}

def reading (f : D ⟶ X) (t : H.Pt) {x y : D.pt (H.seat t)}
    (p : Path (f.an (H.seat t) x) (f.an (H.seat t) y)) :
    Module.Dual ℂ ((Cell.pair f).HB (H.seat t) ℂ 1) where
  toFun c := relValue (f.an (H.seat t)) p (pairB (H.seat t) ℂ 1 f c)
  map_add' _ _ := by rw [map_add,map_add]
  map_smul' _ _ := by rw [map_smul,relValue_smul]; rfl

theorem reading_flat (q : Marking H n (Cell.pair f) 1) (w : C(I,H.Mark)) (j : n)
    (x y : (t : I) → D.pt (H.seat (H.loc (w t))))
    (p : ∀ t, Path (f.an _ (x t)) (f.an _ (y t)))
    (cx : Continuous (fun t => (x t).val)) (cy : Continuous (fun t => (y t).val))
    (cp : Continuous (fun z : I × I => (p z.1 z.2).val)) :
    let v (t : I) := reading f (H.loc (w t)) (p t)
      ((Cell.pair f).castB (H.seat (H.loc (w t))) 1 ℚ ℂ (q.b (w t) j))
    v 0 = v 1 := by
  let e := (H.seat.comp H.loc).comp w
  obtain ⟨b,hb⟩ := q.flat w j
  let a := (algebraMap ℚ ℂ).toAddMonoidHom
  let c := (Cell.pair f).postS (SFT.anProbe e) 1 a b
  have eq (t) : (Cell.pair f).castB (H.seat (H.loc (w t))) 1 ℚ ℂ (q.b (w t) j) =
      (Cell.pair f).evB ℂ 1 e t rfl c := by
    rw [← hb t,castB_apply]
    exact (Cell.pair f).postS_evB ℚ 1 e a t rfl b
  dsimp only
  rw [eq,eq]
  exact probe_square f e x y p cx cy cp c

variable (x y : (t : V) → Fin m → D.pt (H.seat t.val))
    (p : ∀ t i, Path (f.an _ (x t i)) (f.an _ (y t i)))

def moving_tests (q : Marking H n (Cell.pair f) 1) (d : n → (Cell.pair f).HN 1)
    (cx : ∀ i, Continuous (fun t => (x t i).val))
    (cy : ∀ i, Continuous (fun t => (y t i).val))
    (cp : ∀ i, Continuous (fun z : V × I => (p z.1 i z.2).val))
    (sep : ∀ t : V, Function.Injective (fun c : relCohom ℂ (f.an (H.seat t.val)) 1 =>
      fun i => relValue (f.an (H.seat t.val)) (p t i) c))
    (hm : ∀ i j, Maj (fun t : V =>
      reading f t.val (p t i) ((Cell.pair f).periodN t.val.toRingHom 1 (d j)))) :
    PieceTests V q d m where
  read t := LinearMap.pi fun i => reading f t.val (p t i)
  separates t _ _ h := (pairB (H.seat t.val) ℂ 1 f).injective (sep t h)
  flat r i j := by
    let w : C(I,H.Mark) := ⟨_,continuous_subtype_val.comp r.continuous⟩
    let z (t : I) : V := ⟨H.loc (w t),(r t).prop⟩
    have cz : Continuous z := (H.loc.continuous.comp w.continuous).subtype_mk _
    exact reading_flat q w j (fun t => x (z t) i) (fun t => y (z t) i)
      (fun t => p (z t) i) ((cx i).comp cz) ((cy i).comp cz)
      ((cp i).comp ((cz.comp continuous_fst).prodMk continuous_snd))
  maj := hm

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.moving_tests
