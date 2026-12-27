import OAI.AlgebraicGeometry.ZilberPink.AG.Connectivity
import OAI.AlgebraicGeometry.ZilberPink.AG.Dimension

/-! Comparing the two readings of an image. The source has finitely
many connected components. No assumption on equality of their images
or disjointness is needed. -/
noncomputable section
namespace JSP1045.Hecke
open Set OAI.AlgebraicGeometry.ZilberPink AG
variable {X Y : Type} [Var X] [Var Y] (f : X → Y)

theorem inside (closed : ∀ x, ZC (f '' connectedComponent x))
    {Z : Set Y} (hZ : ZI Z) (hf : Z ⊆ range f) :
    ∃ x, Z ⊆ f '' connectedComponent x := by
  classical
  let pick : Set X → Set Y := fun U => f '' {x | ∃ u ∈ U, x ∈ connectedComponent u}
  have eq (U : Set X) (hU : Comp univ U) :
      ∃ x, pick U = f '' connectedComponent x := by
    obtain ⟨x,hx⟩ := hU.nonempty
    have hs := (hU.zi.connected_of_zlc (hU.zlc zlc_univ)).2.subset_connectedComponent hx
    refine ⟨x,congrArg (Set.image f) ?_⟩
    exact Set.ext fun y => ⟨fun ⟨u,hu,hy⟩ => (connectedComponent_eq (hs hu)).symm ▸ hy,
      fun hy => ⟨x,hx,hy⟩⟩
  have cov : Z ⊆ ⋃ U ∈ {U : Set X | Comp univ U}, pick U := by
    intro y hy
    obtain ⟨x,rfl⟩ := hf hy
    obtain ⟨U,hU,hx⟩ := exists_mem_comp (mem_univ x)
    exact mem_biUnion (show U ∈ {U : Set X | Comp univ U} from hU)
      ⟨x,⟨x,hx,mem_connectedComponent⟩,rfl⟩
  obtain ⟨U,hU,h⟩ := hZ.subset_biUnion (a := pick) (finite_comp univ)
    (fun W hw => by obtain ⟨x,e⟩ := eq W hw; rw [e]; exact closed _) cov
  obtain ⟨x,e⟩ := eq U hU
  exact ⟨x,e ▸ h⟩

theorem comp_iff (irr : ∀ x, ZI (f '' connectedComponent x))
    (closed : ∀ x, ZC (f '' connectedComponent x))
    (dim : ∀ x y, dimZ (f '' connectedComponent x) = dimZ (f '' connectedComponent y))
    (Z : Set Y) :
    Comp (range f) Z ↔ ∃ x, Z = f '' connectedComponent x := by
  constructor
  · intro h
    obtain ⟨x,ix⟩ := inside f closed h.zi h.subset
    exact ⟨x,h.maximal (irr x) ix (image_subset_range ..)⟩
  · rintro ⟨x,rfl⟩
    refine ⟨irr x,image_subset_range ..,?_⟩
    intro U hu hx hf
    obtain ⟨y,hy⟩ := inside f closed hu hf
    have e := (irr y).eq_of_dimZ (irr x).nonempty (closed x) (hx.trans hy) (dim y x).le
    exact hx.antisymm (hy.trans e.symm.subset)

end JSP1045.Hecke
#print axioms JSP1045.Hecke.comp_iff
