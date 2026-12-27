import JSP1045.PrymTowerUniversal

/-! Refinement of PrymNodeFamily: retain the identity of line bundles,
including the chosen local coordinates, when constructing the family. -/
noncomputable section
set_option maxHeartbeats 395000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory Set SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

variable {K : Hall} {I : Type} {X : SNC K.A} {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    (M : Moving X z N (Sp.pt K.a.toRingHom))

include M in
theorem Moving.family_line : ∃ F : Family (K := K) M, F.b.bar.hom.lineMap M.m.L = F.m.L := by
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
  refine ⟨⟨w,h,a,Z,b,m,?_,?_⟩,?_⟩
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

  · change (u.bar.hom ≫ t.bar.hom).lineMap (M.m.D.L ^ M.m.n) =
      (u.bar.hom.lineMap (t.bar.hom.lineMap M.m.D.L)) ^ M.m.n
    rw [map_pow,Scheme.Hom.comp_lineMap]
    rfl

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.Moving.family_line
