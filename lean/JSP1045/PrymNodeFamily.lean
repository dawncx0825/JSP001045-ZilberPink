import JSP1045.PrymNodeAxes

/-! A two-parameter moving-node family over a pointed principal
open. The central section is the original marked section, although
the universal family imposes no interior marks. -/
noncomputable section
set_option maxHeartbeats 395000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory Set SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

variable {K : Hall} {w : (planeHall K).A} (a : Axes K w)

namespace Axes

abbrev coord (i : Bool) : a.J.A := a.loc.ψ (MvPolynomial.X i)

lemma zero_coord (i : Bool) : a.zero.ψ (a.coord i) = 0 := by
  change (a.loc.comp a.zero).toHom.ψ (MvPolynomial.X i) = 0
  rw [a.zero_eq]
  exact MvPolynomial.eval_X _

lemma initial (r : a.J.A) (hr : a.J.a r ≠ 0) :
    ∃ (V : Hall) (t : Pass V K) (g : Pass V a.J),
      t.Principal ∧ t.Pointed ∧ g.Pointed ∧ a.proj.comp g = t ∧
      (∀ i, g.ψ (a.coord i) = 0) ∧ IsUnit (g.ψ r) := by
  let := GeometricPeriods.Tin.of_prerequisites
  obtain ⟨V,t,ht,pt⟩ := Pass.inlet (H := K) (a.zero.ψ r)
    (by rw [HallTile.pointed_comm a.zero_pt];exact hr)
  refine ⟨V,t,a.zero.comp t,ht.principal,pt,a.zero_pt.comp pt,?_,?_,ht.unit⟩
  · rw [← Pass.comp_assoc,a.retract,Pass.id_comp]
  · intro i
    change t.ψ (a.zero.ψ (a.coord i)) = 0
    rw [a.zero_coord,map_zero]

end Axes

def unmarked {R : Type} [CommRing R] (Y : SNC R) (i : Fin 0) : base (Sp R) ⟶ Y.U :=
  i.elim0

variable {I : Type} {X : SNC K.A} {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    (M : Moving X z N (Sp.pt K.a.toRingHom))

structure Family (M : Moving X z N (Sp.pt K.a.toRingHom)) where
  w : (planeHall K).A
  norm : origin K w = 1
  a : Axes K w
  Z : SNC a.J.A
  b : SnPair.Cart (Sp.map a.proj.ψ) Z X
  m : MarkedPolynomial Z (unmarked Z) N
  equation : m.s = b.bar.hom.rawMap M.m.s +
    b.bar.hom.rawMap (M.m.D.eval M.c) * Z.bar.π.spCoord (a.coord false) +
    b.bar.hom.rawMap (M.m.D.eval M.d) * Z.bar.π.spCoord (a.coord true)
  auxiliary : m.h = b.bar.hom.rawMap M.m.h

include M in
theorem Moving.family : Nonempty (Family (K := K) M) := by
  let f := (forgetAxes K).ψ
  let p : (planeHall K).A := MvPolynomial.X false
  let q : (planeHall K).A := MvPolynomial.X true
  let Y := X.baseChange (Sp.map f)
  let t := X.cart (Sp.map f)
  have ep : origin K p = 0 := MvPolynomial.eval_X _
  have eq : origin K q = 0 := MvPolynomial.eval_X _
  obtain ⟨w,h,ok⟩ := M.surround t.bar (origin_surjective K) ep eq
  obtain ⟨a⟩ := axes K w h
  let Z := Y.baseChange (Sp.map a.loc.ψ)
  let u := Y.cart (Sp.map a.loc.ψ)
  have e : Sp.map a.loc.ψ ≫ Sp.map f = Sp.map a.proj.ψ := by
    rw [← Sp.map_comp,a.proj_eq]
    rfl
  let b := (u.comp t).cast e
  let D := M.m.D.pull t.bar
  let m : MarkedPolynomial Z (unmarked Z) N :=
    ⟨M.m.ι,D.pull u.bar,M.m.n,M.m.high,M.m.pos,_,_,
      (M.homogeneous f p q).map a.loc.ψ,(M.m.hq.map f).map a.loc.ψ,by
        have bd : targets Z (unmarked Z) = u.bar.hom ⁻¹' (t.bar.hom ⁻¹' (range X.j.hom)ᶜ) := by
          have hz : range Z.j.hom = u.bar.hom ⁻¹' range Y.j.hom := SnPair.range_pullback u.comm.pb
          have hy : range Y.j.hom = t.bar.hom ⁻¹' range X.j.hom := SnPair.range_pullback t.comm.pb
          simp only [targets,iUnion_of_empty,union_empty,hz,hy,preimage_compl]
        rw [bd]
        exact ok a.J.A _ a.loc.ψ a.open_eq.unit Z.bar u.bar⟩
  refine ⟨⟨w,h,a,Z,b,m,?_,?_⟩⟩
  · dsimp only [m,MarkedPolynomial.s,D]
    rw [Embedding.pull_eval,M.evaluate,map_add,map_add,map_mul,map_mul,
      ← Scheme.Hom.comp_spCoord,← Scheme.Hom.comp_spCoord,u.bar.over,
      Scheme.Hom.spCoord_comp_map,Scheme.Hom.spCoord_comp_map]
    change _ = (u.bar.hom ≫ t.bar.hom).rawMap M.m.s +
      (u.bar.hom ≫ t.bar.hom).rawMap (M.m.D.eval M.c) * Z.bar.π.spCoord (a.coord false) +
      (u.bar.hom ≫ t.bar.hom).rawMap (M.m.D.eval M.d) * Z.bar.π.spCoord (a.coord true)
    rw [Scheme.Hom.comp_rawMap]
    rfl
  · dsimp only [m,MarkedPolynomial.h,D]
    rw [Embedding.pull_eval,Embedding.pull_eval]
    change _ = (u.bar.hom ≫ t.bar.hom).rawMap M.m.h
    rw [Scheme.Hom.comp_rawMap]
    rfl

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.Axes.initial
#print axioms JSP1045.Prym.NodeOrbit.Moving.family
