import JSP1045.PinkPureSystems
import JSP1045.PinkBranches
import OAI.AlgebraicGeometry.ZilberPink.AG.Projective
import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothPt
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-! The compact quotient case needs no algebraicity or extension
hypotheses on the automorphic sections. -/

noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain AG
open OAI.NumberTheory.Transcendence Analytic Set
open _root_.AlgebraicGeometry

def CompactQuotient (m : PointedDomain) : Prop :=
  ∃ K : m.Level, IsCompact (range (sheet (D := m.D) K 1 m.p))

variable {m : PointedDomain}

theorem CompactQuotient.representatives (h : CompactQuotient m) (L : m.Level) :
    ∃ C : Set m.dom, IsCompact C ∧ ∀ x : m.dom, ∃ g ∈ m.Gamma L, m.act g x ∈ C := by
  obtain ⟨K,hk⟩ := h
  let J : m.Level := QGrp.Level.inf K L
  have sub : J.val ≤ K.val := inf_le_left
  obtain ⟨C,k,e⟩ := compact_lift (D := m.D) J 1 m.p _
    ((forget_all_proper (D := m.D) (J := J) (K := K) sub).isCompact_preimage hk)
  refine ⟨C,k,fun x => ?_⟩
  obtain ⟨y,hy,he⟩ := e x (mem_range_self x)
  obtain ⟨g,hg,gj⟩ := (proj_eq (D := m.D) J x.val y.val 1 1).mp he.symm
  have gm : g.val ∈ m.moves := (m.moves_iff (m.D.rationalLift g) x).mpr (hg.symm ▸ y.property)
  have hj : m.D.P.diag g ∈ J.val := by simpa using gj
  have gg : g.val ∈ m.Gamma L := ⟨gm,g,hj.2,rfl⟩
  have ey : m.act g.val x = y := Subtype.ext ((act_val gm x).trans hg)
  exact ⟨g.val,gg,ey.symm ▸ hy⟩

theorem compact_pure_branch (p : m.P.Red) (h : CompactQuotient m) :
    Nonempty (Branch m) := by
  obtain ⟨K,I,fi,r,-,-,e⟩ := pure_compact_systems p
  obtain ⟨C,k,hc⟩ := h.representatives K
  obtain ⟨n,F,-,inv,imm⟩ := (e C k).exists
  let Y := ∀ i, CP (F i).J
  have sm : Smooth (model Y).π := smooth_pi fun _ => inferInstance
  have qp : IsQuasiProjective (model Y).π := by
    letI : CategoryTheory.MorphismProperty.IsStableUnderComposition (C := Scheme.{0}) @IsQuasiProjective :=
      ⟨fun f g hf hg => IsQuasiProjective.comp f g⟩
    exact prop_pi @IsQuasiProjective fun _ => inferInstance
  exact ⟨{ level := K
           Y := Y
           smooth := sm
           qp := qp
           f := fun x i => (F i).map ((r i).atPt x)
           imm := fun x => imm x (hc x)
           inv := inv
           compact := fun _ _ => ⟨C,k,fun x _ => hc x⟩ }⟩

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.compact_pure_branch
