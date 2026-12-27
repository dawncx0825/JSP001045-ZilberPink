import JSP1045.PrymVanSlit

/-! A large circle in the pencil gives the deck action if, after
rescaling, it is a loop through a contractible set of good fibers. -/
noncomputable section
namespace JSP1045.Prym.Vanishing
open OAI.NumberTheory.Transcendence MumfordTate.M
open Set Function Filter Topology Betti Pencil Milnor Curves Plane VanPacket Module
open scoped unitInterval

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {F : VanPacket X (B × ℂ)} {s : B} {N : Set (F.PB s)} {a b : F.good}

/-- The quotient by the ambient summand detects triviality on the
whole fiber when the ambient part is nondegenerate. -/
lemma trivial_absolute (a : F.good) (q : Path a a)
    (h : ∀ x, F.tr ℚ 2 (.mk q) x = x)
    (L : cohom ℚ (F.Y a) 1 →ₗ[ℚ] Dual ℚ (cohom ℚ (F.Y a) 1))
    (pair : ∀ x y, L (pullH ℚ (F.route q) 1 x) (pullH ℚ (F.route q) 1 y) = L x y)
    (nd : ∀ y, toKernel F a y = 0 → (∀ x, toKernel F a x = 0 → L x y = 0) → y = 0)
    (y : cohom ℚ (F.Y a) 1) : pullH ℚ (F.route q) 1 y = y := by
  apply sub_eq_zero.mp
  refine nd _ ?_ (fun x hx => ?_)
  · rw [map_sub,← action_toKernel,sub_eq_zero]
    exact Subtype.ext (h _)
  · obtain ⟨u,rfl⟩ := (toKernel_zero x).mp hx
    have e := pair (pullH ℚ (subVal (F.Y a)) 1 u) y
    rw [F.pullH_route_total] at e
    rw [map_sub,e,sub_self]

section Disk

variable {Y P T : Type} [TopologicalSpace Y] [TopologicalSpace P]
    [TopologicalSpace T] [CompactSpace T] [T2Space T]
    {G : VanPacket Y P} {v : G.good}

/-- A loop contained in the parameter disk has trivial monodromy.
Prove this by extending classes from its probe across the disk. -/
theorem disk_return (d : C(T,G.good)) (c : C(I,T)) (endpt : c 0 = c 1)
    (collapse : Collapses (c 0)) (h : d (c 0) = v) (h' : d (c 1) = v)
    (x : cohom ℚ (G.probe (d.comp c)) 1) :
    pullH ℚ (G.atFiber (d.comp c) 0 h) 1 x = pullH ℚ (G.atFiber (d.comp c) 1 h') 1 x := by
  let k : C(G.probe (d.comp c),G.probe d) :=
    ⟨fun z => ⟨(z.val.1,c z.val.2),z.prop⟩, by fun_prop⟩
  obtain ⟨y,hy⟩ := (G.bijective_atFiber ℚ 1 d (c 0) collapse h).2
    (pullH ℚ (G.atFiber (d.comp c) 0 h) 1 x)
  have eq : pullH ℚ k 1 y = x := by
    apply (G.bijective_atFiber ℚ 1 (d.comp c) 0 (.interval _) h).1
    rw [← pullH_comp_apply]
    exact hy
  rw [← eq,← pullH_comp_apply,← pullH_comp_apply]
  congr 2
  exact ContinuousMap.ext fun _ => Subtype.ext (Prod.ext rfl endpt)

/-- Two endpoint maps from a family over a loop in a disk induce
the same H¹ evaluation on any target space. -/
lemma disk_turn (d : C(T,G.good)) (c : C(I,T)) (endpt : c 0 = c 1)
    (collapse : Collapses (c 0)) (h : d (c 0) = v) (h' : d (c 1) = v)
    {W : Type} [TopologicalSpace W] (f : C(G.probe (d.comp c),W))
    (i j : C(G.Y v,W))
    (at0 : ∀ y, f (G.atFiber (d.comp c) 0 h y) = i y)
    (at1 : ∀ y, f (G.atFiber (d.comp c) 1 h' y) = j y)
    (x : cohom ℚ W 1) : pullH ℚ i 1 x = pullH ℚ j 1 x := by
  have e := disk_return d c endpt collapse h h' (pullH ℚ f 1 x)
  rw [← pullH_comp_apply,← pullH_comp_apply,
    show f.comp _ = i from ContinuousMap.ext at0,
    show f.comp _ = j from ContinuousMap.ext at1] at e
  exact e

end Disk
end JSP1045.Prym.Vanishing
#print axioms JSP1045.Prym.Vanishing.disk_turn
