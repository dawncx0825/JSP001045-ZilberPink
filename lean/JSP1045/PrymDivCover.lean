import JSP1045.PrymDivCut

/-! Construction of the projective double cover for any globally
generated line bundle with a finite family of generators. -/
noncomputable section
set_option maxHeartbeats 75000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence PSpace LineBundle

variable {T : Scheme.{0}} {ι : Type} {A : T.Line} {s : ι → T.Raw} {d : T.Raw}

namespace Quad

lemma coords_pull {Y Z : Scheme.{0}} {p : Y ⟶ T} {y : Y.Raw} {g : Y ⟶ PSpace (Option ι)}
    (h : HasCoords g (coords (fun i => p.rawMap (s i)) y)) (a : Z ⟶ Y) :
    HasCoords (a ≫ g) (coords (fun i => (a ≫ p).rawMap (s i)) (a.rawMap y)) := by
  have e : (fun i => a.rawMap (coords (fun i => p.rawMap (s i)) y i)) =
      coords (fun i => (a ≫ p).rawMap (s i)) (a.rawMap y) := by
    funext i
    cases i <;> simp [coords,Scheme.Hom.comp_rawMap]
  rw [← e]
  exact h.comp a

theorem representable [Finite ι] (hs : A.Generates s) (hd : (A^2).Reg d) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ T) (y : Y.Raw),
      IsProjective p ∧ RootUniversal A d p y := by
  obtain ⟨Y,j,hj,he⟩ := closed hs.reg hd
  let p := j ≫ prod.fst
  let g := j ≫ prod.snd
  have e := (he j).mp ⟨𝟙 _,Category.id_comp _⟩
  obtain ⟨y,hy,hy2,hc⟩ := e.solve (hs.pull p) (hasCoords_pull_X g)
  have : IsProjective j := IsProjective.of_isClosedImmersion j
  refine ⟨Y,p,y,inferInstance,⟨hy,hy2⟩,?_,?_⟩
  · intro Z q z hz
    have hg := generates (hs.pull q) hz.reg
    let c := hg.hom
    have hq := (coords_equations _ hz.sq).congr hg.hasCoords (hasCoords_pull_X c)
    obtain ⟨a,ha⟩ := (he (prod.lift q c)).mpr (by rw [prod.lift_fst,prod.lift_snd];exact hq)
    have ep : a ≫ p = q := by simp [p,← Category.assoc,ha]
    have eg : a ≫ g = c := by simp [g,← Category.assoc,ha]
    have h := coords_pull hc a
    rw [ep,eg] at h
    exact ⟨a,ep,coords_unique (hs.pull q) h hg.hasCoords⟩
  · intro Z a b hp hy
    rw [← cancel_mono j]
    apply prod.hom_ext
    · simpa only [Category.assoc] using hp
    · simp only [Category.assoc]
      have h := coords_pull hc a
      rw [hp,hy] at h
      exact h.unique (coords_pull hc b)

end Quad

structure DoubleCover (A : T.Line) (d : T.Raw) where
  Y : Scheme.{0}
  p : Y ⟶ T
  y : Y.Raw
  [projective : IsProjective p]
  universal : RootUniversal A d p y

attribute [instance] DoubleCover.projective

lemma doubleCover {S : Scheme.{0}} {f : T ⟶ S} (hA : A.IsVeryAmple f)
    (hd : (A^2).Reg d) : Nonempty (DoubleCover A d) := by
  obtain ⟨_,_,_,hs,_⟩ := isVeryAmple_iff.mp hA
  obtain ⟨Y,p,y,hp,h⟩ := Quad.representable hs hd
  exact ⟨⟨Y,p,y,h⟩⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.doubleCover
