import JSP1045.PrymDivHyp

/-! A local hypersurface presentation retaining the original
square-root coordinate, rather than its expression in a frame. -/
noncomputable section
set_option maxHeartbeats 75000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Limits Scheme
open OAI.NumberTheory.Transcendence

variable {X Y : Scheme.{0}} {L : X.Line} {d : X.Raw} {p : Y ⟶ X} {y : Y.Raw}

lemma Quad.coord_mul_base {x : Y} {w : Y.Os x} (hw : p.Coord x (fun _ : Unit => w))
    {a : X.Os (p x)} (ha : IsUnit a) :
    p.Coord x (fun _ : Unit => p.mapOs x a * w) := by
  let r := RingHom.id (Y.Os x)
  refine ⟨hw.fpAt,(RingHom.formalCoord_iff_surjective_evalPi hw.smoothAt.formal
    hw.fpAt.essFiniteType r).mpr ?_⟩
  intro b
  obtain ⟨c,hc⟩ := (ha.map (p.mapOs x)).dvd (a := b ())
  obtain ⟨v,hv⟩ := hw.formal.surjective_evalPi r (fun _ => c)
  have e : v w = c := congrFun hv ()
  refine ⟨v,funext fun i => ?_⟩
  cases i
  rw [RingHom.Tangent.evalPi_apply,v.leibniz,e,v.base,mul_zero,add_zero,hc]
  rfl

structure Presentation (d : X.Raw) (p : Y ⟶ X) (y : Y.Raw) (z : Y) where
  A : Scheme.{0}
  V : Scheme.{0}
  j : V ⟶ Y
  [opened : IsOpenImmersion j]
  v : V
  center : j v = z
  i : V ⟶ A
  π : A ⟶ X
  w : A.Raw
  over : i ≫ π = j ≫ p
  root : i.rawMap w = j.rawMap y
  cut : i.IsHypersurface (w ^ 2 - π.rawMap d)
  chart : π.Chart (i v) (fun _ : Unit => w (i v))

attribute [instance] Presentation.opened

open Quad in
private lemma presentFrame {R : CommRingCat.{0}} (a : Sp R ⟶ X) [IsOpenImmersion a]
    (u : (Sp R).Rawˣ) (hu : (a.lineMap L).Reg u.val)
    (h : RootUniversal L d p y) (hd : (L^2).Reg d)
    (z : Y) (hz : p z ∈ Set.range a) : Nonempty (Presentation d p y z) := by
  let b := pullback.fst p a
  let q := pullback.snd p a
  let d' := (u⁻¹).val ^ 2 * a.rawMap d
  have dd : ((a.lineMap L) ^ 2).Reg (a.rawMap d) := by simpa using hd.pull a
  have hr : (1 : (Sp R).Line).Reg d' := by simpa [d'] using (hu.inv.pow 2).mul dd
  obtain ⟨V,i,hi,hV⟩ := standard hr
  have H := (h.baseChange (IsPullback.of_hasPullback p a)).inFrame u hu
  let e := H.equiv hV
  let j := e.hom ≫ b
  let l := down (Sp R)
  let π := l ≫ a
  let w := l.rawMap u.val * varY (Sp R)
  have he : e.hom ≫ q = i ≫ l := H.map_p hV.toRoot
  have hy : e.hom.rawMap (q.rawMap (u⁻¹).val * b.rawMap y) =
      i.rawMap (varY (Sp R)) := H.rawMap_map hV.toRoot
  have hb : b ≫ p = q ≫ a := pullback.condition
  have hj : i ≫ π = j ≫ p := by
    dsimp only [π,j]
    rw [Category.assoc,hb,← Category.assoc e.hom,he,Category.assoc]
  have hw : i.rawMap w = j.rawMap y := by
    dsimp only [w,j]
    rw [map_mul,← hy,map_mul,← RingHom.comp_apply,← Hom.comp_rawMap,← he,
      Hom.comp_rawMap,RingHom.comp_apply,← mul_assoc,← map_mul,← map_mul q.rawMap,Units.mul_inv,
      map_one,map_one,one_mul,Hom.comp_rawMap,RingHom.comp_apply]
  have hf : i.IsHypersurface (w ^ 2 - π.rawMap d) := by
    apply hi.of_mul_unit (u := (l.rawMap (u⁻¹).val) ^ 2)
      (fun x => Pi.isUnit_iff.mp (((u⁻¹).isUnit.map l.rawMap).pow 2) x)
    change varY (Sp R) ^ 2 - l.rawMap ((u⁻¹).val ^ 2 * a.rawMap d) = _
    dsimp only [w,π]
    rw [Hom.comp_rawMap,RingHom.comp_apply,map_mul,map_pow,mul_pow,sub_mul,
      mul_comm (l.rawMap u.val ^ 2),mul_assoc,← mul_pow,← map_mul,Units.mul_inv,
      map_one,one_pow,mul_one,mul_comm]
  have hjz : z ∈ Set.range j := by
    obtain ⟨t,ht⟩ : z ∈ Set.range b := by rw [show b = pullback.fst p a from rfl,Scheme.Pullback.range_fst]; exact hz
    obtain ⟨v,rfl⟩ := e.hom.surjective t
    exact ⟨v,ht⟩
  obtain ⟨v,hv⟩ := hjz
  refine ⟨⟨_,_,j,v,hv,i,π,w,hj,hw,hf,?_⟩⟩
  have hW := coord_mul_base (chart_var (i v)).coord (Pi.isUnit_iff.mp u.isUnit (l (i v)))
  exact (hW.chart (chart_var (i v)).rdim_eq.le).postcomp (a.etaleAt _)

theorem RootUniversal.presentation (h : RootUniversal L d p y) (hd : (L^2).Reg d)
    (z : Y) : Nonempty (Presentation d p y z) := by
  obtain ⟨R,j,_,hz,u,hu⟩ := frame_near L (p z)
  exact presentFrame j u hu h hd z hz

end JSP1045.Prym
#print axioms JSP1045.Prym.RootUniversal.presentation
