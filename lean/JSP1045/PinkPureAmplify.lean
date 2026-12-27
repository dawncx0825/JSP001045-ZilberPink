import JSP1045.PinkPureImmersion

/-! Mixed squares of forms preserve ratios, including their first jets.
Consequently the weight can be chosen uniformly on compact subsets. -/

noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PurePeriod
open OAI.NumberTheory.Transcendence Analytic Filter Topology Set
open FlagLinePower

variable {s : PureDomain} {L : FlagLine s} {Γ : Subgroup s.G}
    {I : Type}

namespace FormList

def cross (u v : L.formSpace Γ) : (sq L).formSpace Γ :=
  ⟨_, ((((double L).form ((L.form u).add (L.form v))).sub
    ((double L).form ((L.form u).sub (L.form v)))).smul (4:ℂ)⁻¹)⟩

lemma cross_eq (u v : L.formSpace Γ) {x : s.D} (h : v.val x ≠ 0) :
    (cross u v).val x = ratio (u.val x) (v.val x) • amp2 (v.val x) := by
  let c := ratio (u.val x) (v.val x)
  change (4:ℂ)⁻¹ • (amp2 (u.val x + v.val x) - amp2 (u.val x - v.val x)) =
    c • amp2 (v.val x)
  rw [← show c • v.val x = u.val x from ratio_smul (L.form u) (L.form v) h]
  funext j
  simp only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,amp2_apply,smul_eq_mul]
  ring

structure Family (L : FlagLine s) (Γ : Subgroup s.G) (I : Type) where
  f : I → L.formSpace Γ
  g : L.formSpace Γ

namespace Family

variable (u : Family L Γ I)

def eval (x : s.D) (i : I) := ratio ((u.f i).val x) (u.g.val x)

def up : Family (sq L) Γ I :=
  ⟨fun i => cross (u.f i) u.g,⟨_,(double L).form (L.form u.g)⟩⟩

lemma eval_up {x : s.D} (h : u.g.val x ≠ 0) :
    u.up.g.val x ≠ 0 ∧ u.up.eval x = u.eval x := by
  have n : u.up.g.val x ≠ 0 := (amp2_zero _).not.mpr h
  exact ⟨n,funext fun i => ratio_eq n (cross_eq (u.f i) u.g h).symm⟩

def Jet (x : s.D) := u.g.val x ≠ 0 ∧ HolImmersionAt u.eval x

lemma jet_open {x : s.D} (h : u.Jet x) : ∀ᶠ y in 𝓝 x, u.Jet y :=
  (((L.form u.g).hol x).continuousAt.eventually_ne h.1).and h.2.eventually

lemma jet_up {x : s.D} (h : u.Jet x) : u.up.Jet x := by
  refine ⟨(u.eval_up h.1).1,h.2.congr ?_⟩
  filter_upwards [u.jet_open h] with y hy
  exact (u.eval_up hy.1).2.symm

def Distinguishes (z : s.D × s.D) := u.g.val z.1 ≠ 0 ∧ u.g.val z.2 ≠ 0 ∧
  (u.eval z.1 = u.eval z.2 → ∃ a ∈ Γ, a • z.1 = z.2)

lemma distinguishes_up {z : s.D × s.D} (h : u.Distinguishes z) : u.up.Distinguishes z := by
  have a := u.eval_up h.1
  have b := u.eval_up h.2.1
  exact ⟨a.1,b.1,fun e => h.2.2 (a.2.symm.trans (e.trans b.2))⟩

lemma near_orbit {x y : s.D} (h : u.Jet x) {g : s.G} (hg : g ∈ Γ) (e : g • x = y) :
    ∀ᶠ z in 𝓝 (x,y), u.Distinguishes z := by
  subst y
  have n : u.g.val (g • x) ≠ 0 := by
    rw [(L.form u.g).eqvt g hg]
    intro eq
    exact h.1 (Matrix.mulVec_injective_of_isUnit (L.unit (s.runit g))
      (eq.trans (Matrix.mulVec_zero _).symm))
  obtain ⟨V,hV,iV⟩ := h.2.injOn
  have a : Tendsto (fun z : s.D × s.D => g⁻¹ • z.2) (𝓝 (x,g • x)) (𝓝 x) := by
    simpa [Function.comp_def] using ((s.hol g⁻¹ (g • x)).continuousAt.tendsto.comp
      (continuous_snd.tendsto (x,g • x)))
  filter_upwards [a hV, (continuous_fst.tendsto (x,g • x)) hV,
    continuous_fst.continuousAt.eventually (((L.form u.g).hol x).continuousAt.eventually_ne h.1),
    continuous_snd.continuousAt.eventually (((L.form u.g).hol (g • x)).continuousAt.eventually_ne n)]
    with z ha hb hx hy
  refine ⟨hx,hy,fun e => ⟨g,hg,?_⟩⟩
  have eq : u.eval (g⁻¹ • z.2) = u.eval z.2 := funext fun j =>
    ratio_invariant (L.form (u.f j)) (L.form u.g) _ (inv_mem hg) _
  exact eq_inv_smul_iff.mp (iV hb ha (e.trans eq.symm))

end Family

lemma family_of_tangent {x : s.D} (h : TangentForms Γ L I x) :
    ∃ u : Family L Γ I, u.Jet x := by
  obtain ⟨f,i,hf,n,t⟩ := h
  exact ⟨⟨fun j => ⟨_,hf j⟩,⟨_,hf i⟩⟩,n,t⟩

lemma family_off [Nonempty I] {x y : s.D} (h : L.Sep Γ x y) (h' : L.Sep Γ y x) :
    ∃ u : Family L Γ I, ∀ᶠ z in 𝓝 (x,y), u.Distinguishes z := by
  obtain ⟨f,hf,nx,zy⟩ := h
  obtain ⟨g,hg,ny,zx⟩ := h'
  let u : Family L Γ I := ⟨fun _ => ⟨f,hf⟩,⟨_,hf.add hg⟩⟩
  have ux : u.g.val x ≠ 0 := by change f x + g x ≠ 0; rwa [zx,add_zero]
  have uy : u.g.val y ≠ 0 := by change f y + g y ≠ 0; rwa [zy,zero_add]
  let j := Classical.arbitrary I
  have ax : u.eval x j = 1 := ratio_eq ux (by change (1:ℂ) • (f x + g x) = f x; rw [one_smul,zx,add_zero])
  have ay : u.eval y j = 0 := ratio_eq uy (by rw [zero_smul]; exact zy.symm)
  have ne : u.eval x j ≠ u.eval y j := by rw [ax,ay]; exact one_ne_zero
  have cont (z) (n : u.g.val z ≠ 0) : ContinuousAt (fun z => u.eval z j) z :=
    (ratio_hol hf (L.form u.g) n).continuousAt
  have a : ContinuousAt (fun z : s.D × s.D => (u.eval z.1 j,u.eval z.2 j)) (x,y) :=
    ((cont _ ux).tendsto.comp (continuous_fst.tendsto (x,y))).prodMk_nhds
      ((cont _ uy).tendsto.comp (continuous_snd.tendsto (x,y)))
  refine ⟨u,?_⟩
  filter_upwards [a.eventually (isClosed_diagonal.isOpen_compl.eventually_mem ne),
    continuous_fst.continuousAt.eventually (((L.form u.g).hol x).continuousAt.eventually_ne ux),
    continuous_snd.continuousAt.eventually (((L.form u.g).hol y).continuousAt.eventually_ne uy)]
    with z hne h₁ h₂
  exact ⟨h₁,h₂,fun e => False.elim (hne (congrFun e j))⟩

end FormList
end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.FormList.Family.jet_up
#print axioms JSP1045.PinkBridge.FormList.Family.near_orbit
#print axioms JSP1045.PinkBridge.FormList.family_off
