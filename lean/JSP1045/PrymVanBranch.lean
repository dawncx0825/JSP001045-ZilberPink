import JSP1045.PrymVanMorse
import JSP1045.PrymVanNodes

/-! Verification of the full Picard–Lefschetz pencil for the
analytification of the linear system, over an arbitrary complex point. -/
noncomputable section
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Scheme Set Filter Topology
open OAI.NumberTheory.Transcendence Analytic Betti MumfordTate.M
open DoubleCover Vanishing

def pencilGraph {T B : Type} [TopologicalSpace T] [TopologicalSpace B]
    (F : VanPacket T (B × ℂ)) (s : B) : F.PB s ≃ₜ F.Z s univ where
  toFun z := ⟨z.val.1,congrArg Prod.fst z.prop,trivial⟩
  invFun y := ⟨(y.val,(F.f y.val).2),Prod.ext y.prop.1 rfl⟩
  left_inv z := by
    have t : (F.f z.val.1).2 = z.val.2 := congrArg Prod.snd z.prop
    exact Subtype.ext (Prod.ext rfl t)
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.fst.subtype_mk _
  continuous_invFun := (continuous_subtype_val.prodMk
    (F.f.continuous.comp continuous_subtype_val).snd).subtype_mk _

namespace BranchSystem
variable {R : Type} [CommRing R] {X : SchFT R} {Y : SchFT ℂ}
    {L : X.X.Line} {s h : X.X.Raw} (W : BranchSystem L s h X.π)
    {σ : R →+* ℂ} (b : SFT.Cart (Sp.map σ) Y X)
    (D : W.system) (u v : W.ι → ℂ) {i : W.ι} (hi : v i ≠ 0)
    [Smooth X.π] [IsLocallyNoetherian X.X] [IsProper X.π]

abbrev splitPacket := W.packet b D (split i u v hi)

abbrev equationOn := pencilEquation W.w X.π (Sp.pt σ) D (split i u v hi)
  (W.splitPacket b D u v hi) 0 u v W.gen.reg (fun _ => rfl) (split_line i u v hi)

lemma equationFrames : (W.equationOn b D u v hi).Frames := by
  intro x
  obtain ⟨a,h⟩ := local_frames (L := L) X.π (Sp.pt σ) x
  refine ⟨mult X.π (Sp.pt σ) a,mult_ne X.π (Sp.pt σ) a,?_⟩
  filter_upwards [h] with z hz
  refine ⟨cont_coeff W.w X.π (Sp.pt σ) W.gen.reg u a z hz,
    cont_coeff W.w X.π (Sp.pt σ) W.gen.reg v a z hz,?_⟩
  intro y hy
  subst z
  exact (cont_root X.π (Sp.pt σ) D a y.val hz).comp continuous_subtype_val.continuousAt

lemma morse (hd : ∀ x, X.π.rdim x = 1) (p : (W.pull b.pb).Pencil u v)
    (z : W.P D u v hi (σ := σ)) (hz : z ∈ W.nodes b D u v hi) :
    MumfordTate.M.Pencil.MorseAt 2 (MumfordTate.M.Pencil.proj (W.family D u v hi) 0) z := by
  have : Smooth Y.π := MorphismProperty.of_isPullback b.pb inferInstance
  let F := W.splitPacket b D u v hi
  let E := W.equationOn b D u v hi
  let g := pencilGraph F 0
  obtain ⟨x,hx,a,t⟩ := hz
  refine MumfordTate.M.Pencil.MorseAt.of_homeomorph g (g := E.t) ?_
    (fun y => congrArg Prod.snd y.prop)
  refine E.morse (W.equationFrames b D u v hi) (g z) ?_ (W.value_zero b D u v hi z a t) ?_
  · exact (W.range_view b v _).mp ⟨x,a.symm⟩
  · change MumfordTate.M.Pencil.MorseAt 1 E.clock (W.q D u v hi z)
    rw [a]
    exact morse_open (W.isOpenEmbedding_view b v) (fun y => (W.eval_time b u v y).symm)
      (p.morseAt (fun y => (Hom.rdim_baseChange b.pb y).trans (hd _)) hx)

theorem isPencil (hd : ∀ x, X.π.rdim x = 1) (p : (W.pull b.pb).Linked u v) :
    MumfordTate.M.Pencil.IsPencil 2 (W.splitPacket b D u v hi).f
      (W.splitPacket b D u v hi).good 0 (W.nodes b D u v hi) :=
  p.isPencil hi (W.criticalPoint b D u v hi) (W.critical_inj b D u v hi)
    (fun z => (W.critical_spec b D u v hi z).1)
    (fun z => (W.critical_spec b D u v hi z).2.2)
    (W.move b D u v hi p.toPencil) (W.morse b D u v hi hd p.toPencil)

theorem sharp [Connectivity] (hd : ∀ x, X.π.rdim x = 1)
    (p : (W.pull b.pb).Linked u v) (a : (W.splitPacket b D u v hi).good)
    [Nontrivial (kernel (W.splitPacket b D u v hi) a)] :
    SharpVariation (action (F := W.splitPacket b D u v hi) (a := a) (b := a)) := by
  have : Smooth Y.π := MorphismProperty.of_isPullback b.pb inferInstance
  have : IsProper Y.π := MorphismProperty.of_isPullback b.pb inferInstance
  have hdY (y) := (Hom.rdim_baseChange b.pb y).trans (hd _)
  obtain ⟨-,fin,coprime,dim⟩ := W.realize b hd p.toPencil
  exact DoubleCover.sharp W.w X.π (Sp.pt σ) D (split i u v hi) (W.splitPacket b D u v hi)
    (fun _ => rfl) 0 u v W.gen.reg (split_line i u v hi) (W.isPencil b D u v hi hd p)
    (path_split (W := W.pull b.pb) (u := u) (v := v) (i := i) hdY hi) dim fin coprime (W.fiber_slc b D _) (p.direction_good hdY hi) a

end BranchSystem
end JSP1045.Prym
#print axioms JSP1045.Prym.BranchSystem.isPencil
#print axioms JSP1045.Prym.BranchSystem.sharp
