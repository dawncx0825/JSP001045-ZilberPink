import JSP1045.PrymNearKernel

/-! Cohomological specialization and variation for simultaneous nodes.
The specialization commutes with every map of tubes, including deck
involutions and restriction to a closed cut. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M Milnor
open scoped unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p : C(X,ℂ)} {q : C(Y,ℂ)} {N : Set X} {D : Set ℂ} {ε : ℝ}

def onLevel {U : Set ℂ} (f : C(X,Y)) (e : ∀ x, q (f x) = p x) :
    C(tube p U,tube q U) :=
  subMap f fun x hx => show q (f x) ∈ U by rw [e]; exact hx

def along (f : C(X,Y)) (e : ∀ x, q (f x) = p x) (y : ℂ) : H q y →ₗ[ℚ] H p y :=
  pullH ℚ (onLevel (U := {y}) f e) 1

lemma along_restrict (f : C(X,Y)) (e : ∀ x, q (f x) = p x)
    {y : ℂ} (hy : y ∈ D) (x : cohom ℚ (tube q D) 1) :
    along f e y (restrict q D hy x) =
      restrict p D hy (pullH ℚ (onLevel f e) 1 x) := by
  unfold along restrict
  rw [← pullH_comp_apply,← pullH_comp_apply]
  rfl

structure Specializes (p : C(X,ℂ)) (D : Set ℂ) (ε : ℝ) (s : H p 0 →ₗ[ℚ] H p ε) : Prop where
  zero : (0 : ℂ) ∈ D
  mem : (ε : ℂ) ∈ D
  all : Surjective (restrict p D zero)
  inj : Injective s
  factor : ∀ x, s (restrict p D zero x) = restrict p D mem x
  fixed : ∀ x, Track p ε (s x) (s x)
  difference : ∀ x y, Track p ε x y → y - x ∈ LinearMap.range s

theorem Specializes.natural {s : H p 0 →ₗ[ℚ] H p ε} {t : H q 0 →ₗ[ℚ] H q ε}
    (hs : Specializes p D ε s) (ht : Specializes q D ε t)
    (f : C(X,Y)) (e : ∀ x, q (f x) = p x) (x : H q 0) :
    s (along f e 0 x) = along f e ε (t x) := by
  obtain ⟨z,rfl⟩ := ht.all x
  rw [along_restrict,hs.factor,ht.factor,along_restrict]

variable [T2Space X]

lemma Nodal.admits (h : Nodal p N) :
    ∃ U ∈ 𝓝 (0 : ℂ), ∀ D ⊆ U, ∀ hd : D ∈ 𝓝 (0 : ℂ), IsClosed D →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ s, Specializes p D ε s := by
  have := h.finite.to_subtype
  obtain ⟨r,hr,j,eq,U,hu,test⟩ := h.detect
  obtain ⟨V,hv,z,surj⟩ := h.central
  refine ⟨U ∩ V,inter_mem hu hv,?_⟩
  intro D sub hd cl
  have zD := mem_of_mem_nhds hd
  have r0 : Surjective (restrict p D zD) := by
    intro x
    obtain ⟨y,rfl⟩ := surj x
    let i := Support.inc (show tube p D ⊆ tube p V from preimage_mono (sub.trans inter_subset_right))
    refine ⟨pullH ℚ i 1 y,?_⟩
    unfold restrict
    rw [← pullH_comp_apply]
    rfl
  obtain ⟨b,hb⟩ := (restrict p D zD).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr r0)
  have id (x) : restrict p D zD (b x) = x := DFunLike.congr_fun hb x
  filter_upwards [self_mem_nhdsWithin,small_radii hr,h.kernel hd cl] with ε he hε kern
  obtain ⟨e,spin',kern⟩ := kern
  let s := (restrict p D e).comp b
  have fac (x) : s (restrict p D zD x) = restrict p D e x := by
    apply sub_eq_zero.mp
    change restrict p D e _ - _ = _
    rw [← map_sub,kern,map_sub,id,sub_self]
  refine ⟨s,zD,e,r0,?_,fac,fun x => track_const e spin' _ ⟨b x,rfl⟩,?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    exact (id x).symm.trans ((kern _).mp hx)
  · intro x y tr
    have huε := (sub e).1
    obtain ⟨v,hv⟩ := lift_of_zero (show fiber p ε ⊆ tube p U from fun z hz =>
      show p z ∈ U by rw [show p z = _ from hz]; exact huε) (y-x)
      (test _ huε 2 _ fun i => track_test (j i) (eq i) he (hε i) tr)
    let i := Support.inc (show tube p D ⊆ tube p U from preimage_mono (sub.trans inter_subset_left))
    refine ⟨restrict p D zD (pullH ℚ i 1 v),?_⟩
    rw [fac]
    unfold restrict
    rw [← pullH_comp_apply]
    exact hv

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Nodal.admits
#print axioms JSP1045.Prym.Near.Specializes.natural
