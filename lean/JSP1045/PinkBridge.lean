import OAI.AlgebraicGeometry.ZilberPink.AG.ZKMap
import OAI.AlgebraicGeometry.ZilberPink.AG.Connectivity
import OAI.AlgebraicGeometry.ZilberPink.AG.Birational
import OAI.AlgebraicGeometry.ZilberPink.AG.Local
import OAI.AlgebraicGeometry.ZilberPink.AG.Normal
import OAI.AlgebraicGeometry.ZilberPink.AG.AnTopology
import OAI.AlgebraicGeometry.ZilberPink.Pink.AdelicMaps
import OAI.AlgebraicGeometry.ZilberPink.Pink.PointedDomainMap
import OAI.AlgebraicGeometry.ZilberPink.Pink.AlignedPlots
import OAI.NumberTheory.Transcendence.Geo.An.Eval
import OAI.NumberTheory.Transcendence.Geo.Analytic.Chart
import JSP1045.Statement

/-! Continuous maps on normal complex varieties with constructible graphs. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology OAI.AlgebraicGeometry.ZilberPink AG
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X Y : Type} [Var X] [Var Y] {f : X → Y}

private lemma closed_constructible {s : Set X} (hk : ZK s) (hc : IsClosed s) : ZC s := by
  have eq := hk.closure_eq
  rw [hc.closure_eq] at eq
  exact eq.symm ▸ (zc_zcl (s := s))

private lemma zi_map {s : Set X} (hs : ZI s) (hc : Continuous f) (hk : ZKMap f) :
    ZI (f '' s) := by
  have hpre : ∀ t : Set Y, ZC t → ZC (f ⁻¹' t) :=
    fun _ ht => closed_constructible (hk.preimage ht.zk) (ht.isClosed.preimage hc)
  let : TopologicalSpace X := zar X
  let : TopologicalSpace Y := zar Y
  have hz : Continuous f := continuous_iff_isClosed.mpr hpre
  exact IsIrreducible.image hs f hz.continuousOn

private lemma morph_irred (hn : NormalVar X) (hi : ZI (univ : Set X))
    (hc : Continuous f) (hk : ZKMap f) : Morph f := by
  let t := range (fun x => (x, f x))
  have tc : ZC t := by
    apply closed_constructible hk.zk
    have eq : t = {z : X × Y | f z.1 = z.2} := by ext ⟨x,y⟩; simp [t]
    change IsClosed t
    rw [eq]
    exact isClosed_eq (hc.comp continuous_fst) continuous_snd
  have : Fact (ZLC t) := ⟨tc.zlc⟩
  let j (x : X) : t := ⟨(x, f x), mem_range_self x⟩
  let p (y : t) := y.val.1
  have hp : Morph p := morph_fst.comp morph_val
  have inv : Function.LeftInverse j p := by rintro ⟨_,x,rfl⟩; rfl
  have it : ZI (univ : Set t) := by
    rw [← imm_val.zi_image_iff, image_univ, Subtype.range_val]
    have a := zi_map hi (continuous_id.prodMk hc) (ZKMap.id.prodMk hk)
    rw [image_univ] at a
    exact a
  have ip := hp.isoMorph_of_normal ⟨inv.injective,fun x => ⟨j x,rfl⟩⟩ it hn
  have mj : Morph j := ip.imm.morph_of_comp Morph.id
  exact morph_snd.comp (morph_val.comp mj)

theorem morph_iff_graph (hn : NormalVar X) (hc : Continuous f) :
    Morph f ↔ ZKMap f := by
  refine ⟨ZKMap.of_morph, fun hk => ?_⟩
  apply Morph.of_morphAt
  intro x
  let u := connectedComponent x
  have ho : ZO u := zo_connectedComponent x
  refine ⟨u, ho, mem_connectedComponent, ?_⟩
  have hu : ZI (univ : Set u) := by
    rw [← imm_val.zi_image_iff, image_univ, Subtype.range_val]
    exact zi_connectedComponent_of_domain (fun x => (hn x).1) x
  exact morph_irred (ho.openImm_val.normalVar hn) hu
    (hc.comp continuous_subtype_val) (hk.precomp morph_val)

end JSP1045.PinkBridge
end

/-! The topological double quotient, constructed with no algebraic model as input. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology OAI.AlgebraicGeometry.ZilberPink AG Pink
open OAI.NumberTheory.Transcendence

variable {D E : Datum}

def cosets (D : Datum) (K : D.Level) : Setoid (D.P.af × D.X) where
  r p q := ∃ g : D.P.pts ℚ, D.rationalLift g • p.2 = q.2 ∧
    q.1⁻¹ * D.P.diag g * p.1 ∈ K.val
  iseqv := by
    constructor
    · intro p
      exact ⟨1,by simp,by simp⟩
    · rintro p q ⟨g,hg,hk⟩
      refine ⟨g⁻¹,?_,?_⟩
      · rw [← hg,map_inv,inv_smul_smul]
      · simpa only [map_inv,mul_inv_rev,inv_inv,mul_assoc] using K.val.inv_mem hk
    · rintro p q t ⟨g,hg,hk⟩ ⟨h,hh,hl⟩
      refine ⟨h*g,?_,?_⟩
      · rw [map_mul,mul_smul,hg,hh]
      · simpa only [map_mul,mul_assoc,mul_inv_cancel_left] using K.val.mul_mem hl hk

abbrev Double (D : Datum) (K : D.Level) := Quotient (cosets D K)

def proj (D : Datum) (K : D.Level) (a : D.P.af) (x : D.X) : Double D K :=
  Quotient.mk (cosets D K) (a,x)

theorem quotient (D : Datum) (K : D.Level) :
    IsQuotientMap (Function.uncurry (proj D K)) :=
  @isQuotientMap_quotient_mk' _ _ (cosets D K)

theorem proj_eq (K : D.Level) (x y : D.X) (a b : D.P.af) :
    proj D K a x = proj D K b y ↔
      ∃ g : D.P.pts ℚ, D.rationalLift g • x = y ∧ b⁻¹ * D.P.diag g * a ∈ K.val :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

theorem nonempty_double (D : Datum) (K : D.Level) : Nonempty (Double D K) :=
  D.good.elim fun x _ => ⟨proj D K 1 x⟩

end JSP1045.PinkBridge
end

/- Adapted from OpenAI math 25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/AlgebraicGeometry/ZilberPink/{Interpretation,Assembly/AnalyticQuotient}.lean.
Apache-2.0. Extracted the sheaf definition and two proofs, changed namespace
and imports to avoid the dependency on the effective enumeration theorems.
The algebraization interface and construction below are new. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink AG
open _root_.AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence Analytic

variable {D : Datum} {S : Type} [Var S] (p : D.P.af → D.X → S)

/-- In addition to `quotient` and `proj_eq`, agreement as analytic spaces.

The condition is at all stalks: `anHolOs` gives the germs of functions of
the analytification. Require that operation to identify those stalks with
the stalks downstairs of the analytic quotient, i.e. germs represented on
an open by functions that pull back to holomorphic functions on X. -/
structure SheafAgreement : Prop where
  inj (y : (model S).ratPt) : Function.Injective ((model S).π.anHolOs y)
  im (y : (model S).ratPt) (f : (model S).ratPt → ℂ) :
    (∃ g, ((model S).π.anHolOs y g).rep =ᶠ[𝓝 y] f) ↔
      ∀ᶠ z in 𝓝 y, ∀ a x, points S (p a x) = z →
        HolAt (f ∘ (points S ∘ p a)) x

namespace SheafAgreement

variable (h : SheafAgreement p)
  (quot : IsQuotientMap (Function.uncurry p))

include h quot

theorem hol (a x) : HolAt (points S ∘ p a) x := by
  have ct : Continuous (points S ∘ p a) :=
    (continuous_iff_continuousAt.mpr fun _ => (Var.hol_points _).continuousAt).comp
      (quot.continuous.comp (continuous_const.prodMk continuous_id))
  apply Scheme.Hom.regAt_an_iff.mpr
  apply Eventually.of_forall
  intro z
  let y := points S (p a z)
  refine ⟨(((model S).π.anSupport _).continuous.comp ct).continuousAt, ?_⟩
  intro v hv
  apply ((h.im y (fun w => w.val.eval v)).mp ?_).self_of_nhds a z rfl
  refine ⟨(model S).π.anRaw _ v y, ?_⟩
  rw [(model S).π.anHolOs_anRaw (x:=y) hv]
  exact rep_holGerm ((model S).π.regAt_eval hv)

theorem stalk (K : D.Level)
    (hmul : ∀ (g : D.plus) (x : D.X), HolAt (fun z => g • z) x)
    (eqn : ∀ (x y : D.X) a b, p a x = p b y ↔
      ∃ g : D.P.pts ℚ, D.rationalLift g • x = y ∧ b⁻¹ * D.P.diag g * a ∈ K.val)
    (a x) (hl : IsLocalHomeomorphOn (p a) ({x} : Set D.X)) :
    Function.Bijective
      ((HolOs.pull _ (hol p h quot a x)).comp ((model S).π.anHolOs _)) := by
  let q := points S ∘ p a
  let y := q x
  have hq : HolAt q x := hol p h quot a x
  obtain ⟨e,he,r⟩ : ∃ e : OpenPartialHomeomorph D.X (model S).ratPt,
      x ∈ e.source ∧ q = e := by
    obtain ⟨e₀,he₀,r₀⟩ := hl x (Set.mem_singleton _)
    let e₁ : S ≃ₜ (model S).ratPt := {
      toEquiv := points S
      continuous_toFun := continuous_iff_continuousAt.mpr fun _ => (Var.hol_points _).continuousAt
      continuous_invFun := continuous_iff_continuousAt.mpr fun _ => (Var.hol_points_symm _).continuousAt
    }
    exact ⟨e₀.trans e₁.toOpenPartialHomeomorph, ⟨he₀,trivial⟩, congrArg (points S ∘ ·) r₀⟩
  have em : e x = y := congrFun r.symm x
  have ht : y ∈ e.target := em ▸ e.map_source he
  have inv : Tendsto e.symm (𝓝 y) (𝓝 x) := by
    have t := (e.continuousAt_symm ht).tendsto
    rwa [show e.symm y = x from em ▸ e.left_inv he] at t
  let A := (model S).π.anHolOs y
  constructor
  · intro b c eq
    change (HolOs.pull q hq) (A b) = (HolOs.pull q hq) (A c) at eq
    have eq' : (A b).rep ∘ q =ᶠ[𝓝 x] (A c).rep ∘ q := by
      apply (HolOs.rep_pull _ hq _).symm.trans
      rw [eq]
      exact HolOs.rep_pull _ hq _
    apply h.inj y
    apply HolOs.ext_rep
    filter_upwards [eq'.comp_tendsto inv, e.eventually_right_inverse ht] with z h₁ h₂
    change (A b).rep (q (e.symm z)) = (A c).rep (q (e.symm z)) at h₁
    rw [show q (e.symm z) = z from (congrFun r _).trans h₂] at h₁
    exact h₁
  · intro b
    let f := b.rep ∘ e.symm
    obtain ⟨g,hg⟩ : ∃ g, (A g).rep =ᶠ[𝓝 y] f := by
      apply (h.im y f).mpr
      filter_upwards [inv.eventually b.holAt_rep.eventually, e.open_target.mem_nhds ht]
        with z hz hz' c t eq
      -- The transition is by a group element.
      obtain ⟨g,hg,hk⟩ := (eqn t (e.symm z) c a).mp ((points S).injective
        (eq.trans (((congrFun r _).trans (e.right_inv hz')).symm)))
      let u := fun t : D.X => D.rationalLift g • t
      have hu : HolAt u t := hmul _ _
      change u t = _ at hg
      rw [← hg] at hz
      apply (hz.comp hu).congr
      have us : u t ∈ e.source := hg ▸ e.map_target hz'
      filter_upwards [hu.continuousAt.tendsto.eventually (e.eventually_left_inverse us)]
        with t' ht'
      have e' := (congrArg (points S)
        ((eqn t' (u t') c a).mpr ⟨g, rfl, hk⟩)).trans (congrFun r _)
      change b.rep (u t') = b.rep (e.symm (points S (p c t')))
      rw [e', ht']
    refine ⟨g, HolOs.ext_rep ((HolOs.rep_pull q hq (A g)).trans ?_)⟩
    apply (hg.comp_tendsto hq.continuousAt).trans
    filter_upwards [e.eventually_left_inverse he] with z hz
    exact congrArg b.rep ((congrArg e.symm (congrFun r _)).trans hz)

end SheafAgreement

/-- An algebraization of the actual topological double quotient, with
the same sheaf of holomorphic functions at every point, including branch points. -/
structure Realization (D : Datum) (K : D.Level) where
  carrier : Type
  [varInst : Var carrier]
  normal : ∀ x, IsDomain ((model carrier).X.Os x) ∧
    IsIntegrallyClosed ((model carrier).X.Os x)
  qp : IsQuasiProjective (model carrier).π
  e : Double D K ≃ₜ carrier
  sheaf : SheafAgreement (D := D) (fun a x => e (proj D K a x))

attribute [instance] Realization.varInst

def Realization.space {D : Datum} {K : D.Level} (R : Realization D K) : Space D K :=
  let q := fun a x => R.e (proj D K a x)
  have hq : IsQuotientMap (Function.uncurry q) :=
    R.e.isQuotientMap.comp (quotient D K)
  have he (x y : D.X) (a b : D.P.af) : q a x = q b y ↔
      ∃ g : D.P.pts ℚ, D.rationalLift g • x = y ∧ b⁻¹ * D.P.diag g * a ∈ K.val :=
    R.e.injective.eq_iff.trans (proj_eq K x y a b)
  { carrier := R.carrier
    normal := R.normal
    qp := R.qp
    proj := q
    quotient := hq
    proj_eq := he
    hol := SheafAgreement.hol q R.sheaf hq
    stalk := SheafAgreement.stalk q R.sheaf hq K D.hol_act he }

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.Realization.space
end

/-! Descent for compatible maps specified on representatives of double quotients. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology OAI.AlgebraicGeometry.ZilberPink AG Pink
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {D E : Datum} {K : D.Level} {Y : Type} [Var Y]

def relation (X : Space D K) (F : D.P.af → D.X → Y) : Set (X × Y) :=
  range fun z : D.P.af × D.X => (X.proj z.1 z.2, F z.1 z.2)

theorem relation_eq (X : Space D K) (F : D.P.af → D.X → Y)
    (g : X → Y) (h : ∀ a x, g (X.proj a x) = F a x) :
    relation X F = range (fun x => (x, g x)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨a,x⟩,rfl⟩
    exact ⟨X.proj a x, Prod.ext rfl (h a x)⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨⟨a,y⟩,rfl⟩ := X.quotient.surjective x
    exact ⟨(a,y), Prod.ext rfl (h a y).symm⟩

theorem descend (X : Space D K) (F : D.P.af → D.X → Y)
    (well : ∀ a x b y, X.proj a x = X.proj b y → F a x = F b y)
    (hc : Continuous (Function.uncurry F)) :
    ZK (relation X F) ↔ ∃ g : X → Y, Morph g ∧ ∀ a x, g (X.proj a x) = F a x := by
  constructor
  · intro hk
    choose lift hl using X.quotient.surjective
    let g : X → Y := Function.uncurry F ∘ lift
    have h (a x) : g (X.proj a x) = F a x := well _ _ _ _ (hl (X.proj a x))
    have eq : g ∘ Function.uncurry X.proj = Function.uncurry F :=
      funext fun z => h z.1 z.2
    have cg : Continuous g := X.quotient.continuous_iff.mpr (eq.symm ▸ hc)
    rw [relation_eq X F g h] at hk
    exact ⟨g, (morph_iff_graph X.normal cg).mpr hk, h⟩
  · rintro ⟨g,mg,h⟩
    rw [relation_eq X F g h]
    exact (ZKMap.of_morph mg).zk

abbrev Models := ∀ D : Datum, ∀ K : D.Level, Space D K

structure Graphs (S : Models) : Prop where
  hecke (D : Datum) (K L : D.Level) (r : D.P.af)
    (_ : ∀ k ∈ K.val, r⁻¹ * k * r ∈ L.val) :
    ZK (relation (S D K) fun a x => (S D L).proj (a * r) x)
  map {D E : Datum} (f : D.Hom E) (K : D.Level) (L : E.Level)
    (_ : ∀ k ∈ K.val, f.φ.af k ∈ L.val) :
    ZK (relation (S D K) fun a x => (S E L).proj (f.φ.af a) (f.map x))

variable {S : Models}

theorem descendHecke (H : Graphs S) (D : Datum) (K L : D.Level) (r : D.P.af)
    (h : ∀ k ∈ K.val, r⁻¹ * k * r ∈ L.val) :
    ∃ g : S D K → S D L, Morph g ∧ ∀ a x, g ((S D K).proj a x) = (S D L).proj (a*r) x := by
  refine (descend (S D K) (fun a x => (S D L).proj (a*r) x) ?_ ?_).mp (H.hecke D K L r h)
  · intro a x b y e
    obtain ⟨g,hg,hk⟩ := ((S D K).proj_eq x y a b).mp e
    apply ((S D L).proj_eq ..).mpr
    refine ⟨g,hg,?_⟩
    simpa only [mul_inv_rev, mul_assoc] using h _ hk
  · exact (S D L).quotient.continuous.comp
      ((continuous_fst.mul continuous_const).prodMk continuous_snd)

theorem descendMap (H : Graphs S) (f : D.Hom E) (K : D.Level) (L : E.Level)
    (h : ∀ k ∈ K.val, f.φ.af k ∈ L.val) :
    ∃ g : S D K → S E L, Morph g ∧
      ∀ a x, g ((S D K).proj a x) = (S E L).proj (f.φ.af a) (f.map x) := by
  refine (descend (S D K) (fun a x => (S E L).proj (f.φ.af a) (f.map x)) ?_ ?_).mp
    (H.map f K L h)
  · intro a x b y e
    obtain ⟨g,hg,hk⟩ := ((S D K).proj_eq x y a b).mp e
    apply ((S E L).proj_eq ..).mpr
    refine ⟨f.φ.pts ℚ g,?_,?_⟩
    · rw [← hg, f.equivariant]
      rfl
    · simpa only [f.φ.af_mul, f.φ.af_inv, f.φ.af_diag] using h _ hk
  · exact (S E L).quotient.continuous.comp
      ((f.φ.continuous_af.comp continuous_fst).prodMk (f.continuous.comp continuous_snd))

def assemble (H : Graphs S) : Pink.System where
  S := S
  hecke D K L r h := (descendHecke H D K L r h).choose
  morph_hecke D K L r h := (descendHecke H D K L r h).choose_spec.1
  hecke_proj D K L r h := (descendHecke H D K L r h).choose_spec.2
  map f K L h := (descendMap H f K L h).choose
  morph_map f K L h := (descendMap H f K L h).choose_spec.1
  map_proj f K L h := (descendMap H f K L h).choose_spec.2

theorem graphs (s : Pink.System) : Graphs s.S where
  hecke D K L r h := by
    rw [relation_eq _ _ _ (s.hecke_proj D K L r h)]
    exact (ZKMap.of_morph (s.morph_hecke D K L r h)).zk
  map f K L h := by
    rw [relation_eq _ _ _ (s.map_proj f K L h)]
    exact (ZKMap.of_morph (s.morph_map f K L h)).zk

theorem criterion (S : Models) : (∃ s : Pink.System, s.S = S) ↔ Graphs S := by
  constructor
  · rintro ⟨s,rfl⟩
    exact graphs s
  · exact fun H => ⟨assemble H,rfl⟩

theorem existence : Nonempty Pink.System ↔ ∃ S : Models, Graphs S :=
  ⟨fun ⟨s⟩ => ⟨s.S,graphs s⟩,fun ⟨_,H⟩ => ⟨assemble H⟩⟩

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.criterion
#print axioms JSP1045.PinkBridge.existence
end

/-! How common algebraic refinements of analytic double quotients suffice
for the mixed input. No descent maps at the two prescribed levels are assumed. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology OAI.AlgebraicGeometry.ZilberPink AG Pink
open OAI.NumberTheory.Transcendence

abbrev Family := ∀ D : Datum, ∀ K : D.Level, Realization D K

def spaces (R : Family) : Models := fun D K => (R D K).space

/-- A common source level for the two coordinate maps. The right-hand map
need not factor through the left-hand map for general K, L and r. -/
def Refinements (R : Family) : Prop :=
  ∀ {D E : Datum} (K : D.Level) (L : E.Level) (f : D.Hom E) (r : E.P.af),
  ∃ (J : D.Level) (u : (R D J).carrier → (R D K).carrier)
    (v : (R D J).carrier → (R E L).carrier), Morph u ∧ Morph v ∧
    ∀ a x, u ((R D J).e (proj D J a x)) = (R D K).e (proj D K a x) ∧
      v ((R D J).e (proj D J a x)) = (R E L).e (proj E L (f.φ.af a * r) (f.map x))

variable {R : Family} {D E : Datum}

theorem refinement_image (H : Refinements R) (K : D.Level) (L : E.Level)
    (f : D.Hom E) (r : E.P.af) :
    ZK (relation (spaces R D K) fun a x =>
      (spaces R E L).proj (f.φ.af a * r) (f.map x)) := by
  obtain ⟨J,u,v,hu,hv,he⟩ := H K L f r
  have eq : relation (spaces R D K) (fun a x =>
      (spaces R E L).proj (f.φ.af a * r) (f.map x)) =
      (fun z => (u z,v z)) '' univ := by
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨a,x⟩,rfl⟩
      exact ⟨(R D J).e (proj D J a x), trivial, Prod.ext (he a x).1 (he a x).2⟩
    · rintro _ ⟨z,_,rfl⟩
      obtain ⟨⟨a,x⟩,hz⟩ := (spaces R D J).quotient.surjective z
      subst z
      exact ⟨(a,x), Prod.ext (he a x).1.symm (he a x).2.symm⟩
  rw [eq]
  exact zk_univ.image (hu.prodMk hv)

theorem graphs_of_refinements (H : Refinements R) : Graphs (spaces R) where
  hecke D K L r _ := by
    have h := refinement_image H K L (Datum.Hom.id D) r
    change ZK (relation (spaces R D K) fun a x =>
      (spaces R D L).proj (D.P.id.af a * r) x) at h
    simpa only [QGrp.id_af] using h
  map f K L _ := by
    simpa only [mul_one] using refinement_image H K L f 1

def special {K : D.Level} (A : Realization D K) (Z : Set A.carrier) : Prop :=
  ∃ (B : Datum) (f : B.Hom D), f.Emb ∧ ∃ r : D.P.af,
    AG.Comp {z | ∃ a x, (∃ b y, A.e (proj D K (f.φ.af b * 1) (f.map y)) =
      A.e (proj D K a x)) ∧ A.e (proj D K (a*r) x) = z} Z

theorem coverage (proved : Statement.Mixed) (H : Refinements R)
    (D : Datum) (K : D.Level) {X : Type} [Var X] (i : X → (R D K).carrier)
    (hi : Imm i) (hc : ZC (range i)) (ho : ZO (range i)) :
    Statement.Conclusion X (fun Z => special (R D K) (i '' Z)) :=
  proved _ _ ⟨assemble (graphs_of_refinements H), D, K, i, hi, hc, ho, fun _ => Iff.rfl⟩

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.coverage
end

#print axioms JSP1045.PinkBridge.morph_iff_graph
#print axioms JSP1045.PinkBridge.nonempty_double
#print axioms JSP1045.PinkBridge.quotient
#print axioms JSP1045.PinkBridge.proj_eq
#print axioms JSP1045.PinkBridge.assemble
#print axioms JSP1045.PinkBridge.graphs_of_refinements
