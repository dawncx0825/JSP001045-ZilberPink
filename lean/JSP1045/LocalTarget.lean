import JSP1045.Presentation

/-! Passage from local uniformizations to the full fixed ambient statement. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set TopologicalSpace
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
open OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

variable {G : AGp (Sp ℂ)} {d : G.SemiData} {Y : Set (Points d)}

def PresentedAt (d : G.SemiData) (Y : Set (Points d)) (x : Points d) : Prop :=
  ∃ O, ZO O ∧ x ∈ O ∧ ∃ p : Presentation d Y O,
    Native Finished p.X ∧ ∀ σ, Nonempty (p.Fibre σ)

attribute [local instance high] zar

theorem finite_of_presentations (l : Bridges) (cy : ZC Y)
    (charts : ∀ x ∈ Y, PresentedAt d Y x) :
    {W | Maximal (Atypical (torsionCoset d) Y) W}.Finite := by
  classical
  choose O op mem packs using (fun x : Y => charts x x.prop)
  obtain ⟨s,h⟩ := (NoetherianSpace.isCompact Y).elim_finite_subcover O op
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem ⟨x,hx⟩⟩)
  let C (x : Y) := {W | Maximal (Atypical (torsionCoset d) Y) W ∧ (W ∩ O x).Nonempty}
  have fin (x : Y) : (C x).Finite := by
    obtain ⟨p,t,f⟩ := packs x
    exact p.finite cy (op x) l t f
  apply (s.finite_toSet.biUnion fun x _ => fin x).subset
  intro W hw
  have a := maximal_coset_optimal d cy hw
  obtain ⟨x,hx⟩ := a.irr.nonempty
  obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (h (a.subset hx))
  exact mem_biUnion hy ⟨hw,x,hx,hy'⟩

theorem direct_semiabelian (l : Bridges)
    (charts : ∀ (G : AGp (Sp ℂ)) (d : G.SemiData) (Y : Set (Points d)),
      ZI Y → ZC Y → ∀ x ∈ Y, PresentedAt d Y x) :
    SemiabelianTarget := by
  intro G d Y i c
  exact finite_of_presentations l c (charts G d Y i c)
end JSP1045
