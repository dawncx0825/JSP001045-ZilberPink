/-
SPDX-License-Identifier: Apache-2.0
The ideal-sheaf argument follows OpenAI/math,
OpenAI and contributors, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/Transcendence/Geo/Proj/ZeroIdeal.lean.
-/
import JSP1045.PrymDivEquations
import OAI.NumberTheory.Transcendence.Geo.Ideal.Line

/-! The closed subscheme defined by the homogeneous equations. -/
noncomputable section
set_option maxHeartbeats 60000
namespace JSP1045.Prym.Quad
open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence PSpace Scheme.IdealSheafData

variable {T : Scheme.{0}} {ι : Type} {A B : T.Line} {s : ι → T.Raw}
    {d : T.Raw} {t : Option ι → T.Raw}

private theorem vanish {e : ι → T.Raw} (he : ∀ i, A.Reg (e i)) :
    ∃ I : T.IdealSheafData, ∀ {Z : Scheme.{0}} (a : Z ⟶ T),
      I ≤ a.ker ↔ ∀ i, a.rawMap (e i) = 0 := by
  choose I hI using fun i => exists_ideal_line (he i)
  refine ⟨⨆ i, I i, fun {Z} a => ?_⟩
  rw [iSup_le_iff]
  apply forall_congr'
  intro i
  rw [a.le_ker_iff_stalk]
  simp only [hI, Ideal.span_le, Set.singleton_subset_iff]
  exact ⟨fun h => funext fun x => h x, fun h x => congrFun h x⟩

theorem cut (hs : ∀ i, A.Reg (s i)) (hd : (A^2).Reg d) (ht : ∀ i, B.Reg (t i)) :
    ∃ I : T.IdealSheafData, ∀ {Z : Scheme.{0}} (a : Z ⟶ T),
      I ≤ a.ker ↔ Equations (fun i => a.rawMap (s i)) (a.rawMap d) (fun i => a.rawMap (t i)) := by
  obtain ⟨I,hI⟩ := vanish (ι := ι × ι) fun ij =>
    ((ht (some ij.1)).mul (hs ij.2)).sub ((ht (some ij.2)).mul (hs ij.1))
  obtain ⟨J,hJ⟩ := vanish (ι := ι) fun i =>
    (((ht none).pow 2).mul ((hs i).pow 2)).sub (((ht (some i)).pow 2).mul hd)
  refine ⟨I ⊔ J, fun {Z} a => ?_⟩
  rw [sup_le_iff,hI,hJ]
  simp only [map_sub,map_mul,map_pow,sub_eq_zero]
  exact ⟨fun h => ⟨fun i j => h.1 (i,j),h.2⟩,fun h => ⟨fun ij => h.cross ij.1 ij.2,h.quad⟩⟩

theorem closed (hs : ∀ i, A.Reg (s i)) (hd : (A^2).Reg d) :
    ∃ (Y : Scheme.{0}) (j : Y ⟶ T ⨯ PSpace (Option ι)), IsClosedImmersion j ∧
      ∀ {Z : Scheme.{0}} (a : Z ⟶ T ⨯ PSpace (Option ι)),
        (∃ b, b ≫ j = a) ↔ Equations (fun i => (a ≫ prod.fst).rawMap (s i))
          ((a ≫ prod.fst).rawMap d) (fun i => (a ≫ prod.snd).rawMap (PSpace.X i)) := by
  let p : T ⨯ PSpace (Option ι) ⟶ T := prod.fst
  have reg : (p.lineMap A ^ 2).Reg (p.rawMap d) := by simpa using hd.pull p
  obtain ⟨I,hI⟩ := cut (s := fun i => p.rawMap (s i)) (fun i => (hs i).pull p) reg
    (fun i => reg_relX T (ι := Option ι) i)
  refine ⟨_,I.subschemeι,inferInstance,fun {Z} a => ?_⟩
  suffices (∃ b, b ≫ I.subschemeι = a) ↔ I ≤ a.ker by
    rw [this,hI]
    simp only [p,relX,Scheme.Hom.comp_rawMap,RingHom.comp_apply]
  refine ⟨?_,fun h => ⟨_,IsClosedImmersion.lift_fac _ _ (I.ker_subschemeι.le.trans h)⟩⟩
  rintro ⟨b,rfl⟩
  simpa only [ker_subschemeι] using b.le_ker_comp I.subschemeι

end JSP1045.Prym.Quad
#print axioms JSP1045.Prym.Quad.closed
