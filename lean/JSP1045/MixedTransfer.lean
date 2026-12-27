/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Pink/Transfer.lean
Changes for JSP1045. Redirect imports to the local real-component proof and its dependents.
-/
module

public import JSP1045.MixedPeriodCompatibility
public import OAI.AlgebraicGeometry.ZilberPink.Pink.AtomPeriods
public import JSP1045.MixedComponentCoverSystem
public import JSP1045.MixedJacobiTests

/-!
# Domain transfer from atoms
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Period AG DegreeEstimates

attribute [local instance 100] LieRing.ofAssociativeRing

def Fleet (s : System) (Q : Qualification) (m : PointedDomain) :=
  ∃ (i : FI) (l : AffinePeriodChart s i), l.p.m = m ∧
    ∃ X : AffineSystem i, X.Good ∧ Q X ∧ l.PeriodCompatibility X

variable {Q : Qualification}

lemma Atoms.pool (a : Atoms Q) (q : Pairs Q) (s : System) :
    AtomFamily (Fleet s Q) where
  prime m h := by
    obtain ⟨K,i,X,g,b,p,_,e⟩ := a.prime s m h
    obtain ⟨l,z,w⟩ := AffinePeriodChart.of_gem (p := m.chunk s K) e g p
    exact ⟨_,l,z,X,g,b,w⟩
  jac S := by
    obtain ⟨m,r,K,i,X,g,-,b,p,_,e⟩ := a.jac s S
    obtain ⟨l,z,w⟩ := AffinePeriodChart.of_gem (p := m.chunk s K) e g p
    exact ⟨m,⟨_,l,z,X,g,b,w⟩,r⟩
  pair := by
    rintro _ _ ⟨i,l,rfl,X,g,b,w⟩ ⟨j,r,rfl,Y,h,c,u⟩
    let k := FI.of (i ⊕ j)
    let e : k ≃ i ⊕ j := Equiv.refl _
    exact ⟨k,l.pair r e,rfl,X.pair Y e,g.pair h e,q X Y e g h b c,w.pair u e⟩

lemma Atoms.ships (a : Atoms Q) (q : Pairs Q) (s : System) :
    Test (Ships s (Ready Q)) := by
  obtain ⟨n,-,K,j,Y,h,t,c,p,_,d⟩ := a.jac s (Dummy.shear 0)
  obtain ⟨r,-,u⟩ := AffinePeriodChart.of_gem (p := n.chunk s K) d h p
  refine (a.pool q s).testing.pair r.p.m ?_
  rintro _ ⟨i,l,rfl,X,g,b,w⟩
  let k := FI.of (i ⊕ j)
  let e : keys k 1 ≃ i ⊕ j :=
    ⟨Prod.snd,fun x => (0,x),fun _ => Prod.ext (Subsingleton.elim ..) rfl,fun _ => rfl⟩
  let v : AffinePeriodChart s (keys k 1) := l.pair r e
  have ready : Ready Q v.tile :=
    ⟨X.pair (k := keys k 1) Y e,g.pair h e,t.pair_right e,
      q (k := keys k 1) X Y e g h b c,(w.pair (k := keys k 1) u e).tunes⟩
  exact v.ships ready

/-- Domain transfer. -/
theorem transfer_theorem (Q : Qualification) : Pairs Q → Atoms Q → Transfers Q := by
  intro q a S _ special cm m
  obtain ⟨s,h⟩ := m.house
  have net := h.network (a.ships q s)
  refine ⟨h.spec,net.transfer,?_⟩
  intro _ c
  exact ⟨h.defined c,net.transfer_defined (fun x e => c x ((h.point _).mpr e))⟩
