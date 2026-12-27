import JSP1045.MarkFamily
import OAI.NumberTheory.Transcendence.Geo.Spread.UnifAGp
import OAI.NumberTheory.Transcendence.Geo.Limit.Approximation
import JSP1045.MarkSpread
import OAI.NumberTheory.Transcendence.Geo.Deligne.Density
import OAI.NumberTheory.Transcendence.IteratedPeriods.MarkedSpreadExistence
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Descent

/-! Spread an arbitrary finite collection of closed subschemes of a
complex semiabelian variety, with a relative SNC compactification.
The base is smooth and geometrically integral over a number field
containing i and the chosen complex point is generic. -/
noncomputable section
namespace JSP1045.BettiFrame.Family

open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence
open PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open Spread SFT IteratedPeriods
attribute [local instance] AGp.GeometryTheory.assemblyStep

theorem hall_spread (A : Subalgebra ℚ ℂ) [Algebra.FiniteType ℚ A] :
    ∃ (H : Hall) (f : A →+* H.A),
      Complex.I ∈ H.E ∧ Function.Injective H.a.toRingHom ∧
      H.a.toRingHom.comp f = A.val.toRingHom ∧
      Set.range H.a.toRingHom ⊆ IntermediateField.adjoin ℚ (insert Complex.I (A : Set ℂ)) := by
  obtain ⟨s,hs⟩ := A.fg_iff_finiteType.mpr inferInstance
  let := MarkedSpreadSupply.holds
  obtain ⟨W,hW,hK⟩ := MarkedSpreadSupply.exists_for (s.finite_toSet.insert Complex.I)
  let := Algebra.compHom W.A (algebraMap ℚ W.E)
  let H : Hall := { E := W.E, A := W.A, geometric := W.geometric, a := ⟨W.A.val.toRingHom, W.A.val.commutes⟩ }
  have h : A ≤ W.A.restrictScalars ℚ := by
    rw [← hs]
    exact Algebra.adjoin_le fun _ hz => hW (Set.mem_insert_of_mem _ hz)
  refine ⟨H,(Subalgebra.inclusion h).toRingHom,?_,Subtype.val_injective,rfl,?_⟩
  · let u : W.A := ⟨Complex.I, hW (Set.mem_insert ..)⟩
    have e : u ^ 2 = -1 := Subtype.ext Complex.I_sq
    have hi : IsIntegral W.E u := IsIntegral.of_pow (n := 2) (by decide)
      (e.symm ▸ isIntegral_one.neg)
    obtain ⟨a,ha⟩ := Geometric.scalar W.geometric hi
    exact show Complex.I ∈ W.E from (show (a : ℂ) = Complex.I from congrArg Subtype.val ha) ▸ a.prop
  · rintro _ ⟨x,rfl⟩
    apply IntermediateField.adjoin.mono ℚ _ _ (Set.insert_subset_insert ?_) (hK x.prop)
    rw [← hs]
    exact Algebra.subset_adjoin

theorem comm_zero_section {S T : Scheme.{0}} {u : S ⟶ T}
    {G : AGp S} {B : AGp T} (a : AGp.Cart u G B) :
    (Cart.base u).Comm a.alg G.zeroHom B.zeroHom := by
  apply Scheme.Hom.ext_pt
  intro R _ x
  rw [Scheme.pt.pt_comp, Scheme.pt.pt_comp, Cart.base_hom, AGp.zeroHom_val, AGp.zeroHom_val]
  exact (a.pt_val rfl (0 : G.pt x)).symm.trans (congrArg AGp.pt.val (map_zero (a.pt rfl)))

theorem factor_group {S T U : Scheme.{0}} {u : S ⟶ T} {v : T ⟶ U} {w : S ⟶ U}
    {G : AGp S} {B : AGp T} {D : AGp U} (a : AGp.Cart w G D)
    (b : AGp.Cart v B D) (e : u ≫ v = w) :
    ∃ c : AGp.Cart u G B, c.alg.hom ≫ b.alg.hom = a.alg.hom := by
  let p := B.cart u
  let k := (p.comp b).cast e
  let c := ((AGp.Cart.ofIso (a.iso k)).comp p).cast (Category.id_comp u)
  refine ⟨c, ?_⟩
  change ((a.iso k).hom.alg.hom ≫ p.alg.hom) ≫ b.alg.hom = _
  rw [Category.assoc]
  have h := (a.comm_iso k).alg.eq
  rw [AGp.id_alg,SFT.id_hom,Category.comp_id] at h
  exact h

private theorem spread_group_stage {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (S : Tower (WithTop I)) [S.Good] (G : AGp (S.obj ⊤))
    (fp : IsFP G.alg.π) (sn : ∃ P : SnPair (S.obj ⊤), P.U = G.alg)
    {ι : Type} [Finite ι] (D : ι → G.alg.X.IdealSheafData) (fg : ∀ j, (D j).FG) :
    ∀ᶠ i : I in atTop, ∃ (B : AGp (S.obj ↑i)) (Q : SnPair (S.obj ↑i))
      (a : AGp.Cart (S.map le_top) G B) (E : ι → B.alg.X.IdealSheafData),
      Q.U = B.alg ∧ ∀ j, (E j).comap a.alg.hom = D j := by
  obtain ⟨c,l,⟨u⟩⟩ := (spread_agp S G fp).exists
  have hs := SnPairSpread.eventual u.alg sn
  have hy := From.all fun j => Tower.lift_ideal (X := u.alg.tower) (fg j)
  refine From.start c ((hs.from_scope.and hy).mono fun i hci h => ?_)
  obtain ⟨Q,e⟩ := h.1 ⊥
  have hh := h.2
  unfold Lifts at hh
  choose z hz using hh
  exact ⟨l.val (Scope.of i hci),Q,u.cart (i := Scope.of i hci) le_top,
    fun j => (z j).val ⊥,e,fun j => (hz j).cart (le_top (a := ⊥))⟩

theorem spread_group [Resolution] {G : AGp (Sp ℂ)} (d : G.SemiData)
    {ι : Type} [Finite ι] (D : ι → G.alg.X.IdealSheafData) (coeff : Finset ℂ) :
    ∃ (H : Hall) (B : AGp (Sp H.A)) (P : SNC H.A)
      (a : AGp.Cart (Sp.map H.a.toRingHom) G B) (E : ι → B.alg.X.IdealSheafData),
      Complex.I ∈ H.E ∧ Function.Injective H.a.toRingHom ∧
      (∀ t ∈ coeff, t ∈ Set.range H.a.toRingHom) ∧ P.U = B.alg ∧
      (Cart.base _).Comm a.alg G.zeroHom B.zeroHom ∧
      ∀ j, (E j).comap a.alg.hom = D j := by
  have := d.good.smooth
  have := d.qp
  obtain ⟨X,hX,-⟩ := SnPair.compactify G.alg
  have fp : IsFP G.alg.π := by constructor
  have h := spread_group_stage (RingTower.fg ℚ ℂ).spec G fp ⟨X,hX⟩ D (fun j => (D j).fg)
  obtain ⟨i,⟨C,Q,b,F,hQ,hF⟩,hi⟩ := (h.and (eventually_ge_atTop coeff)).exists
  let A := Algebra.adjoin ℚ (i : Set ℂ)
  have : Algebra.FiniteType ℚ A := RingTower.finiteType_fg ℚ ℂ i
  change AGp (Sp A) at C
  change SNC A at Q
  change AGp.Cart (Sp.map A.val.toRingHom) G C at b
  obtain ⟨H,f,hI,inj,ef,-⟩ := hall_spread A
  have eq : Sp.map H.a.toRingHom ≫ Sp.map f = Sp.map A.val.toRingHom := by
    rw [← Sp.map_comp,ef]
  let p := C.cart (Sp.map f)
  obtain ⟨a,ha⟩ := factor_group b p eq
  refine ⟨H,_,Q.baseChange (Sp.map f),a,fun j => (F j).comap p.alg.hom,
    hI,inj,?_,?_,comm_zero_section a,?_⟩
  · intro t ht
    let x : A := ⟨t,Algebra.subset_adjoin (hi ht)⟩
    exact ⟨f x,RingHom.congr_fun ef x⟩
  · exact congrArg (fun T : SFT (Sp A) => T.baseChange (Sp.map f)) hQ
  · intro j
    rw [← Scheme.IdealSheafData.comap_comp,ha,hF]

end JSP1045.BettiFrame.Family
#print axioms JSP1045.BettiFrame.Family.spread_group
