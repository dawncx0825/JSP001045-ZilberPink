import OAI.NumberTheory.Transcendence.Geo.Topos.GodAug
import OAI.NumberTheory.Transcendence.Geo.TopSite.Basic
import OAI.NumberTheory.Transcendence.Geo.Topos.Trunc
import JSP1045.PrymDivCechSplit
import OAI.NumberTheory.Transcendence.Geo.Topos.Pairing

/-! Split a closed log differential on a two-open overlap into a
difference of closed log differentials. -/
noncomputable section
set_option maxHeartbeats 150000
namespace JSP1045.Prym.Graph
open CategoryTheory Opposite Function TopologicalSpace
open OAI.NumberTheory.Transcendence

variable {T : Type} [TopologicalSpace T]

abbrev part (U : Opens T) := (TopSite T).yon U
abbrev left (U V : Opens T) : (part (U ⊓ V)).Hom (part U) :=
  (TopSite T).yonMap (homOfLE (show U ⊓ V ≤ U from inf_le_left))
abbrev right (U V : Opens T) : (part (U ⊓ V)).Hom (part V) :=
  (TopSite T).yonMap (homOfLE (show U ⊓ V ≤ V from inf_le_right))

theorem open_excises {U V : Opens T} (h : U ⊔ V = ⊤) (x : T) :
    Excises (left U V x) (right U V x) ((part U).toUnit x) ((part V).toUnit x) where
  comm _ := rfl
  mono := fun a b _ => @Subsingleton.elim (PLift (x ∈ U)) _ a b
  mono' := fun a b _ => @Subsingleton.elim (PLift (x ∈ U ⊓ V)) _ a b
  pull u v _ := ⟨⟨u.down,v.down⟩,rfl,rfl⟩
  lifts t ht := by
    have hx : x ∈ U ⊔ V := by rw [h]; trivial
    have v : x ∈ V := (show x ∈ U ∨ x ∈ V from hx).resolve_left
      (fun u => ht ⟨⟨u⟩,rfl⟩)
    exact ⟨⟨v⟩,rfl,fun _ _ => rfl⟩

theorem closed_split (A : CxSh (TopSite T)) {U V : Opens T} (h : U ⊔ V = ⊤)
    (van : Subsingleton ((A.cut 1).cx.Rsections.H 2))
    (w : (A.sectionCx (part (U ⊓ V))).E 1)
    (hw : (A.sectionCx (part (U ⊓ V))).Cycle w) :
    ∃ u : (A.sectionCx (part U)).E 1, ∃ v : (A.sectionCx (part V)).E 1,
      (A.sectionCx (part U)).Cycle u ∧ (A.sectionCx (part V)).Cycle v ∧
      (A.res (left U V)).f 1 u - (A.res (right U V)).f 1 v = w := by
  let k := (A.cut 1).ι.onSection
  have bij (Z : Sh (TopSite T)) (n : ℤ) (hn : 1 ≤ n) : Bijective ((k Z).f n) :=
    (A.cut 1).ι.onSection_bijective _ n (fun _ _ => Cx.cut.val_bijective hn)
  obtain ⟨z,rfl⟩ := (bij _ 1 le_rfl).2 w
  have hz : ((A.cut 1).cx.sectionCx (part (U ⊓ V))).Cycle z := by
    apply (Cx.cycle_iff (show (1 : ℤ) + 1 = 2 from rfl) _).2
    apply (bij _ 2 (by decide)).1
    rw [← Cx.Hom.comm,hw.d_zero,map_zero]
  obtain ⟨u,v,hu,hv,e⟩ := open_split _ _ _ _ (open_excises h)
    (CxSh.cut.isGE (X := A) (n := 1)) van z hz
  refine ⟨_,_,hu.map (k _),hv.map (k _),?_⟩
  rw [← e,map_sub]
  rfl

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.closed_split
