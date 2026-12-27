import JSP1045.PrymNearGysin
import JSP1045.PrymNearMeridian
import JSP1045.PrymNearUnique

/-! Local invariant cycles in degree one for two compact transverse
components. The proof only uses the geometry of the central fiber and
the actual smooth time coordinate on the complement of one component. -/

noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti Analytic MumfordTate.M Plane

variable {X A : Type} [TopologicalSpace X] [TopologicalSpace A]
    {p : C(X,ℂ)} {N : Set X} {d : C(X,X)} {V U : Set ℂ}

def Fills (p : C(X,ℂ)) (U : Set ℂ) : Prop :=
  ∀ (t : ℂ) (ht : t ∈ U \ {0}) (x : cohom ℚ (tube p (U \ {0})) 1),
    ∃ w, restrict p U ht.1 w = restrict p (U \ {0}) ht x

def remainder (p : C(X,ℂ)) (U : Set ℂ) (B : Set (tube p U)) : Set (Bᶜ : Set (tube p U)) :=
  {z | p z.val.val = 0}

def componentTime (p : C(X,ℂ)) (U : Set ℂ) (B : Set (tube p U)) : C((Bᶜ : Set (tube p U)),Cn 1) :=
  ⟨fun z _ => p z.val.val,by fun_prop⟩

lemma components_fill [Purity] [TracePurity] [CompactSpace A] [Plots X] [Plots A]
    (B : Set (tube p U)) (hB : PureSupport 1 B) (hzero : ∀ z ∈ B, p z.val = 0)
    [PathConnectedSpace B]
    (ha : BettiRegular A) (dim : PureDim A 1) (j : C(A,tube p U))
    (s : Set A) (hf : s.Finite) (hne : s.Nonempty) (ht : Transverse 1 s B j)
    (hr : PureSupport 1 (remainder p U B)) [PathConnectedSpace (remainder p U B)]
    (hn : ∀ b ∈ remainder p U B, NormalCoord (remainder p U B) b (componentTime p U B)) :
    Fills p U := by
  intro t et x
  let D := remainder p U B
  let k : C(fiber p t,(Dᶜ : Set (Bᶜ : Set (tube p U)))) :=
    ⟨fun z => ⟨⟨⟨z.val,show p z.val ∈ U by rw [show p z.val = t from z.prop];exact et.1⟩,
      fun hz => et.2 ((show p z.val = t from z.prop).symm.trans (hzero _ hz))⟩,
      fun hz => et.2 ((show p z.val = t from z.prop).symm.trans hz)⟩,by fun_prop⟩
  let l : C((Dᶜ : Set (Bᶜ : Set (tube p U))),tube p (U \ {0})) :=
    ⟨fun z => ⟨z.val.val.val,z.val.val.prop,z.prop⟩,by fun_prop⟩
  have hp : MapsTo (componentTime p U B) Dᶜ {0}ᶜ :=
    fun _ h e => h (congrFun (show componentTime p U B _ = 0 from e) 0)
  obtain ⟨y,hy⟩ := extend_across_first hr _ hp hn k (fun _ => t)
    (fun e => et.2 (congrFun e 0)) (fun z => funext fun _ => z.prop) (pullH ℚ l 1 x)
  obtain ⟨w,rfl⟩ := extend_across_last hB (gysin_nonzero hB ha dim j hf hne ht) y
  rw [← pullH_comp_apply,← pullH_comp_apply] at hy
  exact ⟨w,hy⟩

def TwoComponents (p : C(X,ℂ)) : Prop :=
  ∀ V ∈ 𝓝 (0:ℂ), ∃ U ∈ 𝓝 (0:ℂ), U ⊆ V ∧ Region U ∧ Fills p U

theorem Nodal.invariant [T2Space X] (h : Nodal p N)
    (sw : ∀ x ∈ N, SwapChart p d x) (two : TwoComponents p) (hv : V ∈ 𝓝 (0:ℂ)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (s : H p 0 →ₗ[ℚ] H p ε), Specializes p V ε s →
      ∀ x, Track p ε x x ↔ x ∈ LinearMap.range s := by
  obtain ⟨D,hD,m⟩ := h.movable sw
  obtain ⟨U,hu,sub,r,fill⟩ := two D hD
  obtain ⟨D',hd',adm⟩ := h.admits
  obtain ⟨W,hw,c,f⟩ := exists_mem_nhds_isClosed_subset (inter_mem hd' (inter_mem hv hu))
  have move (y) (hy : p y ∈ U \ {0}) := m _ (sub hy.1) hy.2
  filter_upwards [adm W (f.trans inter_subset_left) hw c,small_spin hu,self_mem_nhdsWithin]
    with ε a e pos
  obtain ⟨b,hb⟩ := a
  intro s hs x
  constructor
  · intro tr
    have he : (ε:ℂ) ∈ U \ {0} := ⟨e.1,Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < ε from pos))⟩
    obtain ⟨u,hu⟩ := Tube.meridian h.proper r move pos e.2 he tr
    obtain ⟨w,hw⟩ := fill _ he u
    have g := hs.shrink hb (fun _ m => (f m).2.1)
    let z := Tube.res p (show W ⊆ U from fun _ m => (f m).2.2) w
    exact ⟨restrict p W g.zero z,by rw [g.factor];unfold z;rw [Tube.eval_res,hw,hu]⟩
  · rintro ⟨y,rfl⟩
    exact hs.fixed _

theorem Nodal.range_eq_ker [T2Space X] (h : Nodal p N)
    (sw : ∀ x ∈ N, SwapChart p d x) (two : TwoComponents p) (hv : V ∈ 𝓝 (0:ℂ)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (s : H p 0 →ₗ[ℚ] H p ε), Specializes p V ε s →
      ∀ T, Transport p ε T → LinearMap.range s = LinearMap.ker (T - LinearMap.id) := by
  filter_upwards [h.invariant sw two hv] with ε e
  intro s hs T ht
  ext x
  rw [← e s hs,ht,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero]

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.components_fill
#print axioms JSP1045.Prym.Near.Nodal.range_eq_ker
