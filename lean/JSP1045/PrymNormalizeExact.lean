import JSP1045.PrymNormalizeSource
import JSP1045.PrymNearMoved
import JSP1045.PrymNearVariation
import JSP1045.PrymNearCutFixed
import JSP1045.PrymNearInvariant

/-! The two graph bounds needed in arithmetic transport. Neither the
genus of the cover nor a formula for the rank of variation is needed. -/
noncomputable section
set_option maxHeartbeats 390000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set Filter _root_.Topology
open OAI.NumberTheory.Transcendence Betti Cell
open Near Near.Corners Near.Corners.Comparison

variable {T : Scheme.{0}} {X : SFT T} {L : X.X.Line} {a : X.X.Raw}
    (D : DoubleCover L (a^2)) (ha : L.Reg a) (s : T.pt ℂ)
    {M : Type} [TopologicalSpace M] [T2Space M] {p : C(M,ℂ)} {d : C(M,M)}
    {E N : Set M} {V : Set ℂ} {ε : ℝ} {C : Corners p d E N}
    (h : (total D ha).pt s ≃ₜ fiber p 0)
    (e : ∀ x, p (d x) = p x)
    (deck : ∀ z, h ((switch D ha).an s z) = onLevel (U := {(0:ℂ)}) d e (h z))

include deck in
def specializeMinus (B : C.Comparison V ε) :
    (pair (glue D ha)).HB s ℚ 1 →ₗ[ℚ] minusSpace d e ε :=
  (B.S.comp (moved D ha s h)).codRestrict _ fun x => by
    rw [in_minus,LinearMap.comp_apply,← B.spec.natural B.spec]
    have t := (moved_spec D ha s h _ deck).2 (moved D ha s h x) |>.mp ⟨x,rfl⟩
    change along d e 0 _ = -_ at t
    rw [t,map_neg]

include deck
lemma specialize_equiv (B : C.Comparison V ε) (ex : B.S.range = B.delta.ker) :
    Function.Injective (specializeMinus D ha s h e deck B) ∧
    LinearMap.range (specializeMinus D ha s h e deck B) = (B.logMinus e).ker := by
  have f := moved_spec D ha s h _ deck
  refine ⟨fun _ _ he => f.1 (B.spec.inj (congrArg Subtype.val he)),?_⟩
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact Subtype.ext (B.kills _)
  intro hx
  have dx : x.val ∈ B.delta.ker := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
  rw [← ex] at dx
  obtain ⟨y,hy⟩ := dx
  have z : along d e 0 y = -y := by
    apply B.spec.inj
    rw [B.spec.natural B.spec,map_neg,hy]
    exact (in_minus e _).mp x.prop
  obtain ⟨u,hu⟩ := (f.2 y).mpr z
  exact ⟨u,Subtype.ext ((congrArg B.S hu).trans hy)⟩

theorem graph_bounds [Smooth X.π] (dim : ∀ x, X.π.rdim x = 1)
    (nod : Nodal p N) (iv : Involutive d) (sw : ∀ x ∈ N, SwapChart p d x)
    (two : TwoComponents p) (hv : V ∈ 𝓝 (0:ℂ)) (C : Corners p d E N) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ B : C.Comparison V ε,
      let i := specializeMinus D ha s h e deck B
      Function.Injective i ∧ i.range = (B.logMinus e).ker ∧
      (B.logMinus e).ker ≤ B.portion e ∧
      (B.logMinus e).range ≤ (LinearMap.ker (forgetB s ℚ 1 (glue D ha))).map i ∧
      ∀ x : B.portion e, B.readCut iv e x = 0 →
        x.val ∈ (LinearMap.ker (forgetB s ℚ 1 (glue D ha))).map i := by
  filter_upwards [nod.range_eq_ker sw two hv,nod.smooth_variation iv e sw hv,
    C.cut_fixed nod] with ε ex varzero cutzero
  intro B i
  have k : B.S.range = B.delta.ker := ex B.S B.spec B.T B.tr
  obtain ⟨inj,ker⟩ := specialize_equiv D ha s h e deck B k
  have mem (x : minusSpace d e ε) (hx : x ∈ (B.logMinus e).ker)
      (test : ∀ y, B.S y = x.val → ∃ A : Set M, A.Finite ∧ puncture p A y = 0) :
      x ∈ (LinearMap.ker (forgetB s ℚ 1 (glue D ha))).map i := by
    rw [← ker] at hx
    obtain ⟨u,hu⟩ := hx
    obtain ⟨A,hA,kill⟩ := test (moved D ha s h u) (congrArg Subtype.val hu)
    refine ⟨u,?_,hu⟩
    refine graph_of_puncture D ha s h dim hA _ u ?_ kill
    rw [moved,LinearMap.comp_apply,← pullH_comp_apply]
    have id : (fromView h).comp (⟨h,h.continuous⟩ : C(_, _)) = ContinuousMap.id _ :=
      ContinuousMap.ext fun v => h.symm_apply_apply v
    rw [id,pullH_id,LinearMap.id_apply]
  refine ⟨inj,ker,?_,?_,?_⟩
  · intro x hx
    rw [← ker] at hx
    obtain ⟨u,rfl⟩ := hx
    exact B.source_mem _
  · rintro _ ⟨v,rfl⟩
    apply mem _ (B.log_sq e v)
    intro y hy
    exact ⟨N,nod.finite,varzero B.S B.spec B.T B.tr y ⟨v.val,hy.symm⟩⟩
  · intro x hx
    have zero : C.cut ε x.val.val = 0 := by
      rw [← show B.embed (B.readCut iv e x) = C.cut ε x.val.val from
        B.rho_eq iv e (B.toCut e x),hx,map_zero]
    have fix := (B.tr _ _).mp (cutzero _ zero)
    apply mem _ (Subtype.ext (sub_eq_zero.mpr fix))
    intro y hy
    refine ⟨E,C.fin,?_⟩
    apply B.embed_inj iv e
    rw [B.embed_puncture,hy,zero,map_zero]

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.graph_bounds
