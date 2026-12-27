import JSP1045.PrymDivGraphMark
import JSP1045.PrymDivGraphReduction
import Mathlib.Data.Matrix.ColumnRowPartitioned
import JSP1045.PrymDivGraphOpen
import JSP1045.PrymGraphOpenMap

/-! Test the reverse weight implications by ordinary rational classes
on the open curve. The compact antecedent in weight one is an
existential variable, eliminated by taking the kernel of a block. -/
noncomputable section
set_option maxHeartbeats 270000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Function Module Matrix
open OAI.NumberTheory.Transcendence Cell Groups PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open BettiFrame.Family
local notation "η" => algebraMap ℚ ℂ

section
variable {k n l m : Type} [Fintype k] [Fintype n] [Fintype l] [Fintype m]
    [DecidableEq k]

theorem lift_kernel (A : Matrix n k ℚ) (B : Matrix m k ℚ) (P : Matrix m l ℚ)
    (h : ∀ u, A *ᵥ u = 0 → B *ᵥ u ∈ P.mulVecLin.range)
    (x : k → ℂ) (hx : A.map η *ᵥ x = 0) : B.map η *ᵥ x ∈ (P.map η).mulVecLin.range := by
  obtain ⟨_,b,_,e⟩ := Near.rational_columns A.mulVecLin.ker
  have c := (mat_exact_scalar η b A).mpr (mat_exact_iff.mpr e.symm)
  obtain ⟨t,rfl⟩ := (c x).mp hx
  have le : (B*b).mulVecLin.range ≤ P.mulVecLin.range := by
    rintro _ ⟨z,rfl⟩
    rw [mulVecLin_apply,← mulVec_mulVec]
    exact h _ ((mat_exact_iff.mpr e.symm) _ |>.mpr ⟨z,rfl⟩)
  obtain ⟨L,u⟩ := mat_range_lift le
  exact ⟨L.map η *ᵥ t, by rw [mulVecLin_apply,mulVec_mulVec,← Matrix.map_mul,u,
    Matrix.map_mul,← mulVec_mulVec]⟩

theorem lift_compact [DecidableEq l] (U : Matrix n k ℚ) (V : Matrix n l ℚ)
    (A : Matrix m k ℚ)
    (h : ∀ t x, U *ᵥ t = V *ᵥ x → A *ᵥ t = 0)
    (t : k → ℂ) (x : l → ℂ) (hx : U.map η *ᵥ t = V.map η *ᵥ x) :
    A.map η *ᵥ t = 0 := by
  have a := lift_kernel (fromCols U (-V)) (fromCols A 0) (0 : Matrix m l ℚ)
    (by
      intro y hy
      rw [fromCols_mulVec,neg_mulVec,← sub_eq_add_neg,sub_eq_zero] at hy
      rw [fromCols_mulVec,zero_mulVec,add_zero,h _ _ hy];exact zero_mem _)
    (Sum.elim t x) (by
      rw [fromCols_map,fromCols_mulVec_sumElim,Matrix.map_neg _ (map_neg _),
        neg_mulVec,hx,add_neg_cancel])
  obtain ⟨w,hw⟩ := a
  simpa only [mulVecLin_apply,Matrix.map_zero _ (map_zero _),zero_mulVec,fromCols_map,
    fromCols_mulVec_sumElim,add_zero] using hw.symm

end

variable {A : Type} [CommRing A] {n k m : Type} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m]
    {M : MHS n}

theorem opposite [Geo.Mixed]
    (P : SNC A) {D : SchFT A} [Smooth D.π] [IsProjective D.π] (j : D ⟶ P.U)
    (t : A →+* ℂ) (b : Basis n ℚ ((pair j).HB (Sp.pt t) ℚ 1)) (hm : FitsMHS _ b M)
    (T : Matrix m m ℚ) (i : Matrix m k ℚ) (p : Matrix n k ℚ)
    (zero : ∀ u, forgetB (Sp.pt t) ℚ 1 j (b.equivFun.symm (p *ᵥ u)) = 0 →
      i *ᵥ u ∈ T.mulVecLin.range)
    (one : ∀ u, forgetB (Sp.pt t) ℚ 1 j (b.equivFun.symm (p *ᵥ u)) ∈
      (pullB (Sp.pt t) ℚ 1 (singleMap P.j)).range → T *ᵥ (i *ᵥ u) = 0) :
    (∀ u, p.map η *ᵥ u ∈ M.W 0 → i.map η *ᵥ u ∈ (T.map η).mulVecLin.range) ∧
    (∀ u, p.map η *ᵥ u ∈ M.W 1 → T.map η *ᵥ (i.map η *ᵥ u) = 0) := by
  let f := pullB (Sp.pt t) ℚ 1 (inCone (singleMap j))
  let g := pullB (Sp.pt t) ℚ 1 (singleMap P.j)
  let c := Module.finBasis ℚ ((single P.U).HB (Sp.pt t) ℚ 1)
  let d := Module.finBasis ℚ ((single P.bar).HB (Sp.pt t) ℚ 1)
  let U := c.toMatrix (f ∘ b)
  let V := c.toMatrix (g ∘ d)
  have e : Expresses U (f ∘ b) c := Expresses.basis _ _
  have a : Expresses V (g ∘ d) c := Expresses.basis _ _
  have first (v) : f (b.equivFun.symm v) = c.equivFun.symm (U *ᵥ v) := by
    rw [Basis.equivFun_symm_apply,Basis.equivFun_symm_apply,map_sum]
    simp_rw [map_smul]
    exact e.mulVec v
  have second (x) : g (d.equivFun.symm x) = c.equivFun.symm (V *ᵥ x) := by
    rw [Basis.equivFun_symm_apply,Basis.equivFun_symm_apply,map_sum]
    simp_rw [map_smul]
    exact a.mulVec x
  constructor
  · intro u hu
    have l := ((weight_coordinates P j t e a hm _ _).mp hu).2.1 rfl
    apply lift_kernel (U*p) i T _ u (by rw [Matrix.map_mul,← mulVec_mulVec];exact l)
    intro v hv
    exact zero v ((first _).trans (by rw [mulVec_mulVec,hv,map_zero]))
  intro u hu
  obtain ⟨x,hx⟩ := ((weight_coordinates P j t e a hm _ _).mp hu).2.2 rfl
  rw [mulVec_mulVec,← Matrix.map_mul]
  apply lift_compact (U*p) V (T*i) _ u x (by
    rw [Matrix.map_mul,← mulVec_mulVec];exact hx.symm)
  intro v y hy
  rw [← mulVec_mulVec]
  exact one v ⟨d.equivFun.symm y,(second y).trans (by rw [← hy,← mulVec_mulVec];exact (first _).symm)⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.opposite
end

/-! A class whose open restriction comes from the compact curve is
monodromy invariant. If it restricts to a pure graph class, it lies in
the monodromy image. -/
noncomputable section
set_option maxHeartbeats 410000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence Betti Cell
open Near Near.Corners Near.Corners.Comparison

variable {S : Scheme.{0}} {X Y : SFT S} {L : Y.X.Line} {a : Y.X.Raw}
    (D : DoubleCover L (a^2)) (ha : L.Reg a) (i : X ⟶ Y)
    (E : DoubleCover (i.hom.lineMap L) ((i.hom.rawMap a)^2))
    {j : total (X := X) E (ha.pull i.hom) ⟶ total (X := Y) D ha}
    (h : Over D ha i.hom E j.hom) (s : S.pt ℂ)
    {M : Type} [TopologicalSpace M] [T2Space M] {p : C(M,ℂ)} {d : C(M,M)}
    {P N : Set M} {V : Set ℂ} {ε : ℝ} {C : Corners p d P N}
    (k : (total (X := Y) D ha).pt s ≃ₜ fiber p 0)
    (g : (total (X := X) E (ha.pull i.hom)).pt s ≃ₜ punct p P)
    (comm : ∀ v, (g v).val = (k (j.an s v)).val)
    (hd : Involutive d) (e : ∀ x, p (d x) = p x)
    (B : C.Comparison V ε)

variable (deck : ∀ v, k ((switch D ha).an s v) = onLevel (U := {(0:ℂ)}) d e (k v))


include h comm in
theorem rel_opposite [DiscreteTopology ((nodes (X := Y) D ha).pt s)]
    [IsOpenImmersion i.hom]
    (one : LinearMap.range (specializeMinus D ha s k e deck B) = (B.logMinus e).ker)
    (zero : (B.logMinus e).range =
      (LinearMap.ker (forgetB s ℚ 1 (glue D ha))).map (specializeMinus D ha s k e deck B))
    (ker : ∀ x : B.portion e, B.readCut hd e x = 0 →
        x.val ∈ (LinearMap.ker (forgetB s ℚ 1 (glue D ha))).map
          (specializeMinus D ha s k e deck B))
    (u : minusSpace d e ε) (w : (pair (glue E (ha.pull i.hom))).HB s ℚ 1)
    (rel : B.Rel u.val (moved E (ha.pull i.hom) s g w)) :
    (forgetB s ℚ 1 (glue E (ha.pull i.hom)) w = 0 → u ∈ (B.logMinus e).range) ∧
    (forgetB s ℚ 1 (glue E (ha.pull i.hom)) w ∈
      (pullB s ℚ 1 (singleMap i)).range → B.logMinus e u = 0) := by
  obtain ⟨l,im,pull⟩ := open_restriction D ha i E (j := j) h s
  let F := specializeMinus D ha s k e deck B
  have hx (z) : B.Rel (F z).val (moved E (ha.pull i.hom) s g (l z)) := by
    rw [← puncture_into D ha i E (j := j) s k g comm z (l z) (pull z)]
    exact B.embed_puncture _
  have diff (z) (hz : l z = w) : u-F z ∈ (B.logMinus e).range := by
    have cut : B.Rel (u-F z).val 0 := by
      have y := hx z
      rw [hz] at y
      change B.embed _ = C.cut ε (u.val - (F z).val)
      rw [map_zero,map_sub,← show _ = C.cut ε u.val from rel,
        ← show _ = C.cut ε (F z).val from y,sub_self]
    obtain ⟨m,r⟩ := (B.rel_iff hd e _ _).mp cut
    rw [zero]
    exact ker ⟨_,m⟩ r
  constructor
  · intro hw
    obtain ⟨z,hz,eq⟩ := im.ge (show w ∈ LinearMap.ker (forgetB s ℚ 1 (glue E (ha.pull i.hom))) from hw)
    have hF : F z ∈ (B.logMinus e).range := zero.ge ⟨z,hz,rfl⟩
    simpa only [sub_add_cancel] using add_mem (diff z eq) hF
  rintro ⟨y,hy⟩
  obtain ⟨z,hz⟩ := surjective_forgetB s ℚ (glue D ha) one_ne_zero y
  have t : w - l z ∈ LinearMap.ker (forgetB s ℚ 1 (glue E (ha.pull i.hom))) := by
    rw [LinearMap.mem_ker,map_sub,rel_forget D ha i E h s k g comm hd e B z (l z) (hx z),hz,hy,sub_self]
  obtain ⟨a,_,ea⟩ := im.ge t
  have h' := diff (a+z) (by rw [map_add,ea,sub_add_cancel])
  obtain ⟨v,hv⟩ := h'
  have nil : B.logMinus e (u-F (a+z)) = 0 := by rw [← hv];exact B.log_sq e v
  have fix : B.logMinus e (F (a+z)) = 0 := one.le ⟨_,rfl⟩
  rwa [map_sub,fix,sub_zero] at nil

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.rel_opposite
end

