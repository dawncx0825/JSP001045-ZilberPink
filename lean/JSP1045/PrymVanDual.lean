import JSP1045.PrymVanScale
import OAI.NumberTheory.Transcendence.Curves.PathTopology

/-! Horizontal functions on the varying quotient. They glue across
open covers, and extend uniquely on clean regions. -/
noncomputable section
namespace JSP1045.Prym.Vanishing
open OAI.NumberTheory.Transcendence MumfordTate.M
open Set Function Filter Topology Betti Pencil Milnor Curves Plane VanPacket Slit
open scoped unitInterval

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {F : VanPacket X (B × ℂ)} {s : B} {N : Set (F.PB s)} {a b c : F.good}
    {U V W : Set ℂ}

@[simp] lemma act_symm (g : πpath a b) (x : kernel F a) :
    action g.symm (action g x) = x := Subtype.ext (by simp)

@[simp] lemma symm_act (g : πpath a b) (x : kernel F b) :
    action g (action g.symm x) = x := Subtype.ext (by simp)

@[simp] lemma act_refl (x : kernel F a) : action (.refl a) x = x := Subtype.ext (by simp)

abbrev Tests (F : VanPacket X (B × ℂ)) := ∀ a : F.good, kernel F a → ℚ

def Flat (s : B) (U : Set ℂ) (L : Tests F) : Prop :=
  ∀ {a b : F.good} (q : Path a b), (∀ i, F.Over s U (q i)) →
    ∀ x, L b (action (.mk q) x) = L a x

variable {L M : Tests F}

lemma Flat.mono (f : Flat s U L) (sub : V ⊆ U) : Flat s V L :=
  fun q h => f q (fun i => (h i).mono sub)

lemma Flat.congr (f : Flat s U L) (e : ∀ a, F.Over s U a → M a = L a) : Flat s U M := by
  intro a b q h x
  rw [e a (q.source ▸ h 0),e b (q.target ▸ h 1),f q h]

lemma Flat.along (f : Flat s U L) (g : Flat s V M) (q : Path a b)
    (h : ∀ i, F.Over s (U ∩ V) (q i)) (eq : L a = M a) : L b = M b := by
  ext x
  obtain ⟨y,rfl⟩ := (action (F := F) (.mk q)).surjective x
  rw [f q (fun i => (h i).mono inter_subset_left),g q (fun i => (h i).mono inter_subset_right),eq]

lemma flat_union (u : IsOpen U) (v : IsOpen V)
    (f : Flat s U L) (g : Flat s V L) : Flat s (U ∪ V) L := by
  let A := {a : F.good | F.Over s (U ∪ V) a}
  let j := subVal A
  have k : Continuous (fun x => (j x).val.2) :=
    (continuous_subtype_val.comp j.continuous).snd
  have tr : ∀ x y : A, ∀ q : πpath x y, ∀ z,
      L (j y) (action (q.map j) z) = L (j x) z := by
    apply path_induction
    · rintro x y z ⟨q⟩ ⟨r⟩ h t w
      have m := congrArg Path.Homotopic.Quotient.mk (q.map_trans r j.continuous)
      change L (j z) (action (.mk ((q.trans r).map j.continuous)) w) = _
      rw [m,Path.Homotopic.Quotient.mk_trans,action_trans]
      exact (t _).trans (h _)
    intro x
    have loc {W : Set ℂ} (o : IsOpen W) (h : Flat s W L) (m : (j x).val.2 ∈ W) :
        ∃ T ∈ 𝓝 x, ∀ y z (q : Path y z), range q ⊆ T →
          ∀ a, L (j z) (action ((Path.Homotopic.Quotient.mk q).map j) a) = L (j y) a := by
      refine ⟨_,(o.preimage k).mem_nhds m,fun y z q e => ?_⟩
      exact h (q.map j.continuous) (fun i => ⟨(q i).prop.eq,e (mem_range_self i)⟩)
    exact x.prop.mem.elim (loc u f) (loc v g)
  intro a b q h x
  let r : Path (⟨a,q.source ▸ h 0⟩ : A) (⟨b,q.target ▸ h 1⟩ : A) :=
    ⟨⟨fun t => ⟨q t,h t⟩,q.continuous.subtype_mk _⟩,Subtype.ext q.source,Subtype.ext q.target⟩
  exact tr _ _ (.mk r) x

lemma Flat.glue (u : IsOpen U) (v : IsOpen V) (f : Flat s U L) (g : Flat s V M)
    (e : ∀ a, F.Over s (U ∩ V) a → L a = M a) :
    ∃ R, Flat s (U ∪ V) R ∧ ∀ a, F.Over s U a → R a = L a := by
  classical
  let R : Tests F := fun a => if F.Over s U a then L a else M a
  have r (a) (ha : F.Over s U a) : R a = L a := by simp [R,ha]
  refine ⟨R,flat_union u v (f.congr r) (g.congr ?_),r⟩
  intro a ha
  by_cases m : F.Over s U a
  · exact (r _ m).trans (e _ ⟨m.eq,m.mem,ha.mem⟩)
  simp [R,m]

namespace PencilH1

def Reads (F : VanPacket X (B × ℂ)) (s : B) {c : F.good}
    (φ : kernel F c → ℚ) (U : Set ℂ) : Prop :=
  ∀ a : F.good, F.Over s U a → ∀ g : πpath a c,
    ∃ L : Tests F, Flat s U L ∧ ∀ x, L a x = φ (action g x)

variable {φ : kernel F c → ℚ}

lemma reads_of_paths (u : ∀ b, F.Over s U b → ∃ q : Path a b, ∀ i, F.Over s U (q i))
    (h : ∀ g : πpath a c, ∃ L : Tests F, Flat s U L ∧ ∀ x, L a x = φ (action g x)) :
    Reads F s φ U := by
  intro b hb k
  obtain ⟨q,hq⟩ := u _ hb
  obtain ⟨L,f,e⟩ := h ((Path.Homotopic.Quotient.mk q).trans k)
  refine ⟨L,f,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := (action (F := F) (.mk q)).surjective x
  rw [f q hq,e,action_trans]

lemma reads_clean (h : ∀ a, ∀ ha : F.Over s U a, Bijective (ha.eval 1))
    (u : ∀ a b, F.Over s U a → F.Over s U b → ∃ q : Path a b, ∀ i, F.Over s U (q i)) :
    Reads F s φ U := by
  classical
  intro a ha k
  choose q hq using fun b hb => u a b ha hb
  let L : Tests F := fun b => if hb : F.Over s U b then
    fun x => φ (action k ((action (F := F) (.mk (q b hb))).symm x)) else 0
  have e (b) (hb : F.Over s U b) (z) :
      L b (toKernel F b (hb.eval 1 z)) = φ (action k (toKernel F a (ha.eval 1 z))) := by
    simp only [L,hb,↓reduceDIte]
    rw [← ha.horizontal hb (q b hb) (hq b hb),← action_toKernel,LinearEquiv.symm_apply_apply]
  refine ⟨L,?_,?_⟩
  · intro b d p hp x
    have hb : F.Over s U b := p.source ▸ hp 0
    have hd : F.Over s U d := p.target ▸ hp 1
    obtain ⟨y,rfl⟩ := toKernel_surj F b x
    obtain ⟨z,rfl⟩ := (h b hb).2 y
    rw [action_toKernel,hb.horizontal hd p hp,e,e]
  · intro x
    obtain ⟨y,rfl⟩ := toKernel_surj F a x
    obtain ⟨z,rfl⟩ := (h a ha).2 y
    exact e a ha z

variable (p : PencilH1 F s N)
include p

lemma joins_reads : Joins (Reads F s φ) p.holes := by
  intro U V u v r _ hu hv
  rcases U.eq_empty_or_nonempty with rfl|nu
  · rwa [empty_union]
  rcases V.eq_empty_or_nonempty with rfl|nv
  · rwa [union_empty]
  obtain ⟨a,ha⟩ := p.exists_over (u.inter v) (u.crossing v r nu nv)
  have h := ha.mono inter_subset_left
  refine reads_of_paths (fun _ => p.path r (h.mono subset_union_left)) ?_
  intro g
  obtain ⟨L,f,e⟩ := hu a h g
  obtain ⟨M,t,i⟩ := hv a (ha.mono inter_subset_right) g
  have j (b) (hb : F.Over s (U ∩ V) b) : L b = M b := by
    obtain ⟨q,hq⟩ := p.path (u.inter v) ha hb
    exact f.along t q hq ((funext e).trans (funext i).symm)
  obtain ⟨R,w,k⟩ := f.glue u.isOpen v.isOpen t j
  exact ⟨R,w,fun x => (congrFun (k a h) x).trans (e x)⟩

end PencilH1
end JSP1045.Prym.Vanishing
#print axioms JSP1045.Prym.Vanishing.PencilH1.joins_reads
