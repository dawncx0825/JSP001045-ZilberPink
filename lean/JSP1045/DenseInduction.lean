import JSP1045.TrueEstimates

/-! Work on any nonempty open of a closed irreducible stratum. Keep
maximality relative to the original Y throughout the induction. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set Module
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
open OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
variable {G : AGp (Sp ℂ)} {d : G.SemiData} {Y O : Set (Points d)}

theorem finite_on_strata {B : Type} [Var B] (A : Set B → Prop)
    (i : ∀ W, A W → ZI W) {Y : Set B}
    (charts : ∀ Z ⊆ Y, ZI Z → ZC Z → ∃ U, ZO U ∧ (Z ∩ U).Nonempty ∧
      {W | A W ∧ W ⊆ Z ∧ (W ∩ U).Nonempty}.Finite)
    (Z : Set B) (sub : Z ⊆ Y) (iz : ZI Z) (cz : ZC Z) :
    {W | A W ∧ W ⊆ Z}.Finite := by
  induction en : dimZ Z using Nat.strong_induction_on generalizing Z with
  | h n ih =>
    obtain ⟨U,op,ne,fr⟩ := charts Z sub iz cz
    have step (T) (c : Comp (Z \ U) T) : {W | A W ∧ W ⊆ T}.Finite := by
      have st : T ⊆ Z := c.subset.trans sdiff_subset
      have ct := c.zc (cz.sdiff op)
      have lt : dimZ T < n := by
        rw [← en]
        by_contra! le
        have eq := iz.eq_of_dimZ c.nonempty ct st le
        obtain ⟨x,hx,h⟩ := ne
        exact (c.subset (eq.symm ▸ hx)).2 h
      exact ih _ lt T (st.trans sub) c.zi ct rfl
    apply (fr.union ((finite_comp (Z \ U)).biUnion step)).subset
    rintro W ⟨a,s⟩
    by_cases e : (W ∩ U).Nonempty
    · exact Or.inl ⟨a,s,e⟩
    obtain ⟨T,c,t⟩ := (i W a).exists_comp (show W ⊆ Z \ U from
      fun x hx => ⟨s hx,fun hu => e ⟨x,hx,hu⟩⟩)
    exact Or.inr (mem_biUnion c ⟨a,t⟩)

namespace Presentation
variable (p : Presentation d Y O)

theorem lifted_finite (cy : ZC Y) (l : Bridges)
    (fin : Native Finished p.X) (fibres : ∀ σ, Nonempty (p.Fibre σ)) :
    {S | Lifted d Y p.F p.j S}.Finite := by
  let _ : Fact (ZLC p.F) := ⟨p.closed.zlc⟩
  have sub (S) (h : Lifted d Y p.F p.j S) : S ⊆ p.F ∩ p.D := by
    refine subset_inter h.1 (fun x hx => p.agree x (h.1 hx) ?_)
    exact (maximal_coset_optimal d cy h.2.2.2).subset (subset_zcl (mem_image_of_mem p.j hx))
  refine (complex_fibre_finite l p.good p.tate p.base fin p.inp p.cd p.dd p.closed
      (Lifted.countable p.morph) (fun _ h => h.2.2.1) (fun _ h => h.2.1)
      sub (fun _ h _ k => Lifted.anti h k p.morph) (fun _ h => Lifted.returns p.tag h)
      p.b p.ι (fun _ _ => rfl) p.gen (fun y hy => funext (p.fixed y hy)) ?_)
  intro S h e k z _ _ σ y hy hk
  obtain ⟨f⟩ := fibres σ
  have hs := Lifted.transport (show Lifted d Y p.F p.j S from h) σ f.a
    Subset.rfl rfl f.comm
  have yd := spread_min ((sub S h).trans inter_subset_right) p.cd p.dd (conj_subset_spread σ hy)
  have cc : ZC (f.a.e '' Y) := f.a.closed cy
  refine ⟨⟨f.G',f.d',_,⟨(conj_zc σ p.closed).zlc⟩,f.j',f.morph,_,_,hs.1,rfl,
    cc,hs.2.2.2,f.around y (hs.1 hy) yd,?_⟩⟩
  exact fun x hx => f.compat k x hx.1 hx.2

theorem on_stratum (cy : ZC Y) (v : p.Verified) {Z U : Set (Points d)}
    (op : ZO U) (cov : Z ∩ U ⊆ O) :
    {W | Maximal (Atypical (torsionCoset d) Y) W ∧ W ⊆ Z ∧ (W ∩ U).Nonempty}.Finite := by
  let : Fact (ZLC p.F) := ⟨p.closed.zlc⟩
  obtain ⟨c⟩ := v.comparison
  have fin := p.lifted_finite cy bridges v.arithmetic fun σ =>
    p.fibre_of (p.separated_off v.separated) v.reverse σ (p.compare c σ)
  apply (fin.image (fun S => zcl (p.j '' S))).subset
  rintro W ⟨h,s,hw⟩
  have i := (maximal_coset_optimal d cy h).irr
  have e : W ∩ U ⊆ W ∩ p.j '' p.F := fun x hx => ⟨hx.1,p.cov (cov ⟨s hx.1,hx.2⟩)⟩
  exact Lifted.covers h cy p.closed p.morph ((i.subset_zcl_inter op hw).trans (zcl_mono e))

end Presentation
end JSP1045
