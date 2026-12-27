import OAI.NumberTheory.Transcendence.Geo.An.StalkFlat
import OAI.NumberTheory.Transcendence.Geo.An.Henselian
import OAI.AlgebraicGeometry.ZilberPink.AG.EtaleCoord

/-! Detection of analytic functions by jets on smooth lifts. -/
noncomputable section
namespace JSP1045.PinkBridge
open CategoryTheory IsLocalRing _root_.AlgebraicGeometry
open OAI.AlgebraicGeometry.ZilberPink AG
open OAI.NumberTheory.Transcendence Analytic

section
open HolRing
variable {Z : Scheme.{0}} (π : Z ⟶ Sp ℂ) (z : π.An (Sp.pt (.id ℂ)))

private lemma constant_lift (c : ℂ) :
    ∃ r, π.anOs z r = algebraMap ℂ _ c := by
  let s := Sp.pt (.id ℂ)
  have e : Function.Surjective s.evalOs := by
    intro t
    refine ⟨(Sp ℂ).germOs ⊤ _ trivial (Sp.adj (𝟙 (Sp ℂ)) t),?_⟩
    rw [Scheme.pt.evalOs_germOs_top, Scheme.pt.evalΓ_adj, Scheme.pt.pt_id]
    exact DFunLike.congr_fun (Sp.toRingHom_pt (.id ℂ)) t
  obtain ⟨r,hr⟩ := e c
  exact ⟨π.baseOs z r,(π.anOs_base z r).trans (congrArg _ hr)⟩

/-- Algebraic germs represent all finite jets. This does not require
smoothness or reducedness of the analytic target. -/
theorem approximate_anOs (n : ℕ) (a : π.AOs z) :
    ∃ b, a - π.anOs z b ∈ (maximalIdeal _ ^ n).map (π.anOs z) := by
  induction n generalizing a with
  | zero => exact ⟨0,by rw [pow_zero,Ideal.one_eq_top,Ideal.map_top]; trivial⟩
  | succ n ih =>
    obtain ⟨I,_,v,f,_,hf,ha⟩ := π.exists_anExpr a
    let r i := v i z.val.support
    let u i := π.anOs z (r i)
    have hf' : AnalyticAt ℂ f (value ∘ u) := by
      have e : value ∘ u = z.val.eval ∘ v := funext fun _ => π.value_anOs z _
      rw [e]; exact hf
    obtain ⟨w,hw,_⟩ := op_sub_const hf'
    change op f u = a at ha
    obtain ⟨c,hc⟩ := constant_lift π z (f (value ∘ u))
    choose d hd using fun i => constant_lift π z (value (u i))
    let g i := r i - d i
    have eg i : π.anOs z (g i) = u i - algebraMap ℂ _ (value (u i)) := by
      rw [show g i = r i - d i from rfl,map_sub,hd]
    have mg i : g i ∈ maximalIdeal _ := by
      rw [← maximalIdeal_comap (π.anOs z), Ideal.mem_comap, HolRing.mem_maximalIdeal_iff,eg,
        map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self]
    choose b hb using fun i => ih (w i)
    refine ⟨c + ∑ i, g i * b i,?_⟩
    rw [map_add,map_sum,hc,← sub_sub,← ha,hw,← Finset.sum_sub_distrib]
    apply Ideal.sum_mem
    intro i _
    rw [map_mul,← eg,← mul_sub,pow_succ',Ideal.map_mul]
    exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ (mg i)) (hb i)

end

private theorem contraction {R S B C : Type*}
    [CommRing R] [CommRing S] [CommRing B] [CommRing C]
    (f : R →+* S) (g : B →+* C) (u : R →+* B) (v : S →+* C)
    (comm : ∀ r, g (u r) = v (f r)) (flat : v.FaithfullyFlat)
    (I : Ideal R) (a : B) (b : R)
    (h : a - u b ∈ I.map u) (e : g a = 0) : f b ∈ I.map f := by
  let := v.toAlgebra
  have : Module.FaithfullyFlat S C := flat
  have k := Ideal.mem_map_of_mem g h
  rw [map_sub,e,zero_sub,Ideal.neg_mem_iff,comm,Ideal.map_map,
    show g.comp u = v.comp f from RingHom.ext comm,← Ideal.map_map] at k
  have eq : Ideal.comap v ((I.map f).map v) = I.map f :=
    Ideal.comap_map_eq_self_of_faithfullyFlat (B := C) _
  rw [← eq]
  exact k


private theorem vanish_upstairs {A B : SchFT ℂ} (p : A ⟶ B)
    (x : A.ratPt) (y : B.ratPt) (e : p.pt x = y)
    (sm : A.π.SmoothAt x.val.support)
    (a : B.π.AOs y) (ha : B.π.anHolOs y a = 0) :
    p.hom.mapAOs (π := A.π) (ρ := B.π) (𝟙 _) (by simp) x y
      (congrArg Subtype.val e) a = 0 := by
  subst y
  apply (Scheme.Hom.SmoothAt.bijective_anHolOs (x := x) sm).1
  rw [map_zero]
  have e := p.hom.anHolOs_naturality (π := A.π) (ρ := B.π)
    (𝟙 _) (by simp) (Scheme.pt.pt_id _) x
  have h := DFunLike.congr_fun e a
  let H := HolOs.pull _ (p.hom.regAt_anSq (π := A.π) (π' := B.π)
    (𝟙 _) (by simp) (Scheme.pt.pt_id (Sp.pt (.id ℂ))) x)
  calc
    _ = H (B.π.anHolOs (p.pt x) a) := h
    _ = 0 := (congrArg H ha).trans (map_zero H)

variable {X Y : Type} [Var X] [Var Y] {q : X → Y}

/-- A fibrewise algebraic ideal-contraction criterion suffices to
detect germs on a possibly singular target by their pointwise values. -/
theorem anHolOs_injective (hq : Morph q) (y : Y) (sm : ∀ x, q x = y → SmoothPt x)
    (jets : ∀ n : ℕ, ∀ b : (model Y).X.Os (supp y),
      (∀ x : X, ∀ e : q x = y, hq.arrow.hom.mapOs' (supp x) (supp y)
        ((hq.hom_supp x).trans (congrArg supp e)) b ∈
        (maximalIdeal _ ^ n).map (hq.arrow.hom.mapOs' (supp x) (supp y)
          ((hq.hom_supp x).trans (congrArg supp e)))) → b ∈ maximalIdeal _ ^ n) :
    Function.Injective ((model Y).π.anHolOs (points Y y)) := by
  let z := points Y y
  let u := (model Y).π.anOs z
  let H := (model Y).π.anHolOs z
  have no := (model Y).π.noetherian_AOs z
  have detect (a : (model Y).π.AOs z) (ha : H a = 0) : a = 0 := by
    have h := (map_maximalIdeal_lt_top u).ne
    rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ h,Ideal.mem_iInf]
    intro n
    rw [← Ideal.map_pow]
    obtain ⟨b,hb⟩ := approximate_anOs _ z n a
    have bm : b ∈ maximalIdeal _ ^ n := by
      apply jets n b
      intro x e
      let t := points X x
      have he : hq.arrow.pt t = z := (hq.arrow_points x).trans (congrArg (points Y) e)
      let f := hq.arrow.hom.mapOs' (supp x) (supp y)
        ((hq.hom_supp x).trans (congrArg supp e))
      let g := hq.arrow.hom.mapAOs (π := (model X).π) (ρ := (model Y).π)
        (𝟙 _) (by simp) t z (congrArg Subtype.val he)
      let v := (model X).π.anOs t
      exact contraction f g.toRingHom u v
        (fun r => hq.arrow.hom.mapAOs_anOs (π := (model X).π) (ρ := (model Y).π)
          (𝟙 _) (by simp) t z (congrArg Subtype.val he) r)
        ((model X).π.faithfullyFlat_anOs t) _ a b hb
        (vanish_upstairs hq.arrow t z he (sm x e) _ ha)
    have hh := Ideal.add_mem _ hb (Ideal.mem_map_of_mem _ bm)
    rwa [sub_add_cancel] at hh
  intro a b e
  apply sub_eq_zero.mp
  exact detect _ (by rw [map_sub, sub_eq_zero]; exact e)

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.approximate_anOs
#print axioms JSP1045.PinkBridge.anHolOs_injective

