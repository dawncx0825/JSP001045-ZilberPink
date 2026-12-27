import OAI.NumberTheory.Transcendence.Geo.Along.Betti

/-! The two fiber tests for the auxiliary map are invariant under
an arbitrary cartesian change of base between pointed schemes. -/
noncomputable section
namespace JSP1045.BettiFrame.Family
open AlgebraicGeometry CategoryTheory Function SFT
open OAI.NumberTheory.Transcendence Cell

variable {S T : Scheme.{0}} {v : S ⟶ T} {s : S.pt ℂ} {t : T.pt ℂ}
    {X Y : SFT S} {U V : SFT T}
    {a : Cart v X U} {b : Cart v Y V} {f : X ⟶ Y} {g : U ⟶ V}

def SliceFiber {S : Scheme.{0}} {X Y : SFT S} (s : S.pt ℂ) (f : X ⟶ Y) :=
  PathConnectedSpace (X.pt s) ∧ Injective (pullB s ℚ 1 (singleMap f))

theorem fiber_change (e : v.pt s = t) (h : a.Comm b f g) :
    SliceFiber s f ↔ SliceFiber t g := by
  have l := (Along.isCart_singleCart a).bijective_pullB ℚ 1 e
  have r := (Along.isCart_singleCart b).bijective_pullB ℚ 1 e
  have q := (Along.comm_singleCart h).pullB ℚ 1 e
  let w := a.ptHomeo e
  constructor
  · rintro ⟨_,inj⟩
    refine ⟨w.surjective.pathConnectedSpace w.continuous,fun x y eq => r.1 (inj ?_)⟩
    rw [q,q,eq]
  · rintro ⟨_,inj⟩
    refine ⟨w.symm.surjective.pathConnectedSpace w.symm.continuous, ?_⟩
    intro x y eq
    obtain ⟨x,rfl⟩ := r.2 x
    obtain ⟨y,rfl⟩ := r.2 y
    rw [q,q] at eq
    rw [inj (l.1 eq)]

end JSP1045.BettiFrame.Family
#print axioms JSP1045.BettiFrame.Family.fiber_change
