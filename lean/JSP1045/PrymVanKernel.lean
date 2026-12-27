/-
SPDX-License-Identifier: Apache-2.0
The conjugation argument adapts SharpPencil.sharp by OpenAI and contributors at
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/MumfordTate/M/MonoPL.lean
It is applied here to the kernel in degree two, the quotient of H¹ by
ambient classes, rather than the entire relative group.
-/
import JSP1045.PrymVanNode
import JSP1045.PrymVanSpan

noncomputable section
namespace JSP1045.Prym.Vanishing
open OAI.NumberTheory.Transcendence MumfordTate.M
open Set Function Filter Topology Betti Pencil Milnor Curves Plane VanPacket Module Matrix
open scoped unitInterval

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {F : VanPacket X (B × ℂ)} {s : B} {N : Set (F.PB s)} {a b c : F.good}

def kernel (F : VanPacket X (B × ℂ)) (a : F.good) : Submodule ℚ (F.E ℚ 2 a) :=
  LinearMap.ker (πH ℚ (subVal _) 2)

def toKernel (F : VanPacket X (B × ℂ)) (a : F.good) :
    cohom ℚ (F.Y a) 1 →ₗ[ℚ] kernel F a :=
  (δH ℚ _ (show (1:ℤ)+1 = 2 by rfl)).codRestrict _ fun x =>
    (exact_δH_πH ℚ _ _).apply_apply_eq_zero x

lemma toKernel_surj (F : VanPacket X (B × ℂ)) (a : F.good) :
    Surjective (toKernel F a) := by
  intro x
  obtain ⟨y,hy⟩ := (exact_δH_πH ℚ _ (show (1:ℤ)+1 = 2 by rfl) _).mp x.prop
  exact ⟨y,Subtype.ext hy⟩

lemma toKernel_zero (v : cohom ℚ (F.Y a) 1) :
    toKernel F a v = 0 ↔ v ∈ range (pullH ℚ (subVal (F.Y a)) 1) := by
  rw [Subtype.ext_iff]
  exact exact_pullH_δH ℚ _ (show (1:ℤ)+1 = 2 by rfl) v

def action (p : πpath a b) : kernel F a ≃ₗ[ℚ] kernel F b where
  toFun x := ⟨F.tr ℚ 2 p x.val,(F.π_tr ℚ 2 p _).trans x.prop⟩
  invFun x := ⟨F.tr ℚ 2 p.symm x.val,(F.π_tr ℚ 2 p.symm _).trans x.prop⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' c x := Subtype.ext (map_smul _ _ _)

@[simp] lemma action_val (p : πpath a b) (x : kernel F a) :
    (action p x).val = F.tr ℚ 2 p x.val := rfl

@[simp] lemma action_trans (p : πpath a b) (q : πpath b c) (x : kernel F a) :
    action (p.trans q) x = action q (action p x) := Subtype.ext (by simp)

lemma action_toKernel (p : Path a b) (x : cohom ℚ (F.Y a) 1) :
    action (.mk p) (toKernel F a x) = toKernel F b (pullH ℚ (F.route p) 1 x) :=
  Subtype.ext (F.tr_δ ℚ 2 p (show (1:ℤ)+1 = 2 by rfl) x)

namespace PencilH1

variable (p : PencilH1 F s N)
include p

lemma live_of_one {z : F.PB s} (hz : z ∈ N) {ε : ℝ}
    (m : Meridian F.good (line s (F.pr s z)) ε)
    (x : F.E ℚ 2 m.base) (hx : F.tr ℚ 2 m.loop x ≠ x) : p.Live := by
  intro w hw δ n
  obtain ⟨l,r,hr,ok⟩ := p.links z w hz hw
  obtain ⟨g,hg⟩ := m.conjugate n l r hr ok
  refine ⟨F.tr ℚ 2 g x,fun h => hx ((F.tr ℚ 2 g).injective ?_)⟩
  rw [← tr_trans_apply,← hg,tr_trans_apply,h]

lemma detect (live : p.Live) (x : kernel F a)
    (fixed : ∀ z ∈ N, ∀ ε, ∀ m : Meridian F.good (line s (F.pr s z)) ε,
      ∀ q : πpath a m.base, F.tr ℚ 2 m.loop (F.tr ℚ 2 q x.val) = F.tr ℚ 2 q x.val) : x = 0 := by
  refine Subtype.ext (p.globalize _ x.prop ?_)
  intro z hz
  obtain ⟨D,d,h⟩ := p.node hz
  exact ⟨D,d,fun U sub u => by
    obtain ⟨ε,m,hu,ext,_⟩ := h U sub u
    exact ⟨_,hu,fun q => ext _ live (fixed z hz ε m q)⟩⟩

theorem sharp (live : p.Live) (a : F.good) :
    SharpVariation (action (F := F) (a := a) (b := a)) := by
  by_cases ne : N.Nonempty
  swap
  · exact ⟨.refl a, ⟨0, fun x _ => Subtype.ext (by simp)⟩, fun x _ =>
      p.detect live x fun z hz => (ne ⟨_,hz⟩).elim⟩
  obtain ⟨z,hz⟩ := ne
  obtain ⟨D,hD,h⟩ := p.node hz
  obtain ⟨ε,m,_,_,⟨k,hk⟩,_⟩ := h D subset_rfl hD
  suffices near : SharpVariation (action (F := F) (a := m.base) (b := m.base)) by
    let q : πpath a m.base := .mk (p.joined.joined a m.base).some
    exact near.transport _ (action q)
      fun g => ⟨(q.trans g).trans q.symm, fun x => Subtype.ext (by simp)⟩
  refine ⟨m.loop, ⟨k.comp (kernel F m.base).subtype,fun x h => Subtype.ext (hk x.val h)⟩,
    fun x hx => p.detect live x ?_⟩
  intro y hy δ n q
  obtain ⟨l,r,hr,ok⟩ := p.links y z hy hz
  obtain ⟨g,hg⟩ := n.conjugate m l r hr ok
  apply (F.tr ℚ 2 g).injective
  rw [← tr_trans_apply, ← hg, tr_trans_apply, ← tr_trans_apply F ℚ _ q g]
  exact congrArg Subtype.val (hx _)

end PencilH1
end JSP1045.Prym.Vanishing
#print axioms JSP1045.Prym.Vanishing.PencilH1.sharp
