import JSP1045.PinkPureProject
import JSP1045.PinkPureCharts
import OAI.AlgebraicGeometry.ZilberPink.AG.CPSlice

/-! A single finite projective evaluation on the saturation of a given
compact set. Different compact sets may require different weights. -/

noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Analytic Filter Topology Set
open FormList

variable {s : PureDomain} {L : FlagLine s} {Γ : Subgroup s.G}

/-- The image is cut out by forms on one and the same line. -/
structure FormSystem (L : FlagLine s) (Γ : Subgroup s.G) where
  J : Type
  [nonempty : Nonempty J]
  [finite : Finite J]
  f : J → L.formSpace Γ

attribute [instance] FormSystem.nonempty FormSystem.finite

namespace FormSystem
variable (F : FormSystem L Γ)

abbrev map := project F.f

theorem invariant {g} (hg : g ∈ Γ) (x) : F.map (g • x) = F.map x :=
  project_invariant F.f g hg x

def Works (C : Set s.D) : Prop :=
  (∀ x ∈ C, (∃ j, (F.f j).val x ≠ 0) ∧ HolImmersionAt F.map x) ∧
  ∀ x ∈ C, ∀ y ∈ C, F.map x = F.map y → ∃ g ∈ Γ, g • x = y

theorem works_saturation {F : FormSystem L Γ} {C B : Set s.D} (w : F.Works C)
    (h : ∀ x ∈ B, ∃ g ∈ Γ, g • x ∈ C) : F.Works B := by
  constructor
  · intro x hx
    obtain ⟨g,hg,e⟩ := h x hx
    obtain ⟨⟨j,n⟩,i⟩ := w.1 _ e
    have m : HolImmersionAt (fun t => g • t) x :=
      ⟨s.hol g x,fun y => g⁻¹ • y,s.hol _ _,.of_forall fun _ => inv_smul_smul _ _⟩
    refine ⟨⟨j,fun z => n ?_⟩,(i.comp (f := fun t => g • t) m).congr
      (.of_forall fun t => F.invariant hg t)⟩
    rw [(L.form (F.f j)).eqvt _ hg,z,Matrix.mulVec_zero]
  · intro x hx y hy u
    obtain ⟨g,hg,a⟩ := h x hx
    obtain ⟨b,hb,e⟩ := h y hy
    obtain ⟨l,hl,k⟩ := w.2 _ a _ e ((F.invariant hg x).trans (u.trans (F.invariant hb y).symm))
    exact ⟨_,mul_mem (inv_mem hb) (mul_mem hl hg),by rw [mul_smul,mul_smul,k,inv_smul_smul]⟩

theorem from_lists {I : Type} [Finite I] (t : Finset (FormList.Family L Γ I)) :
    ∃ F : FormSystem L Γ, ∀ u ∈ t, Contains F.f u := by
  let J := Option (↥t × Option I)
  let f : J → L.formSpace Γ
    | none => 0
    | some (z,none) => z.val.g
    | some (z,some i) => z.val.f i
  exact ⟨⟨J,f⟩,fun u h => ⟨fun i => ⟨some (⟨u,h⟩,some i),rfl⟩,⟨some (⟨u,h⟩,none),rfl⟩⟩⟩

theorem compact_systems [CManifold s.D] (p : Peak L) (w : SummableAction Γ)
    {C : Set s.D} (k : IsCompact C) :
    ∀ᶠ n in atTop, ∃ F : FormSystem (FlagLinePower.high L n) Γ, F.Works C := by
  filter_upwards [compact_tests p w k] with n hn
  obtain ⟨t,jet,pair⟩ := hn
  obtain ⟨F,hF⟩ := from_lists t
  refine ⟨F,fun x hx => ?_,fun x hx y hy => ?_⟩
  · obtain ⟨u,hu,j⟩ := jet x hx
    obtain ⟨i,hi⟩ := (hF _ hu).denom
    exact ⟨⟨i,by rw [hi]; exact j.1⟩,(hF _ hu).immersion j⟩
  · obtain ⟨u,hu,v⟩ := pair x hx y hy
    exact (hF _ hu).reflects v
def chart (j : F.J) : FormList.Family L Γ F.J := ⟨F.f,F.f j⟩

open AG _root_.AlgebraicGeometry.PSpace in
theorem dimZ_bound {C : Set s.D} {d : ℕ} (h : ∀ x ∈ C, ∃ j, (F.f j).val x ≠ 0)
    (b : ∀ j, dimZ ((F.chart j).eval '' {x | (F.chart j).g.val x ≠ 0}) ≤ d) :
    dimZ (F.map '' C) ≤ d := by
  let g := fun (j : F.J) (v : F.J → ℂ) => ofChart j (fun i => v i.val)
  have mg (j) : Morph (g j) := (morph_ofChart j).comp
    (f := fun v : F.J → ℂ => fun i : {i // i ≠ j} => v i.val) (Morph.pi fun i => morph_apply i.val)
  let S (j : F.J) := (F.chart j).eval '' {x | (F.chart j).g.val x ≠ 0}
  have e : F.map '' C ⊆ ⋃ j ∈ (univ : Set F.J), g j '' S j := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨j,n⟩ := h x hx
    obtain ⟨k,q⟩ := norm_project F.f n
    exact mem_iUnion₂.mpr ⟨j,mem_univ _,_,⟨x,n,rfl⟩,
      (congrArg (g j) q.symm).trans k.ofChart_normVec⟩
  exact (dimZ_mono e).trans (dimZ_biUnion_le (finite_univ) fun j _ =>
    (dimZ_image_le (mg j) (S j)).trans (b j))

end FormSystem

variable {m : PointedDomain}

theorem PrimeForms.compact (r : PrimeForms m) {C : Set m.dom} (k : IsCompact C) :
    ∀ᶠ n in atTop, ∃ F : FormSystem (r.lamp n) r.group, F.Works (r.atPt '' C) := by
  have : CManifold r.data.directStage.D := r.a.target.manifold
  exact FormSystem.compact_systems r.peak (pure_summable r.data r.neat) (k.image r.a.f.cont)

theorem pure_compact_systems (p : m.P.Red) :
    ∃ (K : m.Level) (I : Type) (_ : Fintype I) (r : I → PrimeForms m),
      Groups.DefinedOver.LevelNeat K.val ∧ (∀ i, (r i).AtLevel K) ∧
      ∀ C : Set m.dom, IsCompact C → ∀ᶠ n : ℕ in atTop,
      ∃ F : ∀ i, FormSystem ((r i).lamp n) (r i).group,
      (∀ i, (F i).Works ((r i).atPt '' C)) ∧
      let f := fun x i => (F i).map ((r i).atPt x)
      (∀ g ∈ m.Gamma K, ∀ y, f (m.act g y) = f y) ∧
      ∀ x, (∃ g ∈ m.Gamma K, m.act g x ∈ C) → HolImmersionAt f x := by
  obtain ⟨K,I,fi,r,hk,h,t,-⟩ := pure_charts p
  refine ⟨K,I,fi,r,hk,h,fun C k => ?_⟩
  filter_upwards [eventually_all.mpr fun i => (r i).compact k] with n hn
  choose F hF using hn
  refine ⟨F,hF,fun g hg y => ?_,fun x hx => ?_⟩
  · funext i
    dsimp only [PrimeForms.atPt]
    rw [(r i).a.f.act (m.Gamma_moves K hg)]
    exact (F i).invariant (g := ⟨_,(r i).a.f.moves (m.Gamma_moves K hg)⟩) (h i g hg) _
  · obtain ⟨g,hg,hx⟩ := hx
    apply t.compose x (Y := fun i => CP (F i).J) (fun i => (F i).map)
    intro i
    let b : (r i).a.target.moves := ⟨_,(r i).a.f.moves (m.Gamma_moves K hg)⟩
    have z : b • (r i).atPt x ∈ (r i).atPt '' C :=
      ⟨_,hx,(r i).a.f.act (m.Gamma_moves K hg) x⟩
    have w := FormSystem.works_saturation (s := (r i).data.directStage) (F := F i)
      (B := {(r i).atPt x}) (hF i) (by intro y hy; obtain rfl := Set.mem_singleton_iff.mp hy; exact ⟨b,h i g hg,z⟩)
    exact (w.1 _ (mem_singleton _)).2

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.FormSystem.dimZ_bound
#print axioms JSP1045.PinkBridge.FormSystem.compact_systems
#print axioms JSP1045.PinkBridge.pure_compact_systems
