import JSP1045.PrymNearRigid
import JSP1045.PrymNearInto

/-! The actual split central model has the required transport
compatibility over the entire coefficient base. -/
noncomputable section
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Function SFT
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems
open Central

namespace Central

variable {T : Scheme.{0}} {X : SFT T} {L : X.X.Line} {s : X.X.Raw}
    (D : DoubleCover L (s^2)) (hs : L.Reg s)
    {B : Type} [TopologicalSpace B] (f : C(B,T.pt ℂ))

structure Stable : Prop where
  rel : (Cell.pair (glue D hs)).Stiff (SFT.anOver T) f
  half : (Cell.pair (left D hs)).Stiff (SFT.anOver T) f
  full : (single (total D hs)).Stiff (SFT.anOver T) f

lemma stable [StiffGeometry] (a : ((SFT.anOver T).obj X).Rigid f)
    (b : ((SFT.anOver T).obj (total D hs)).Rigid f)
    (c : ((SFT.anOver T).obj (nodes D hs)).Rigid f) : Stable D hs f := by
  constructor
  · apply stiff_of_rigid
    rintro (i|i)
    · exact c
    · exact a
  · apply stiff_of_rigid
    rintro (i|i)
    · exact a
    · exact b
  · exact stiff_of_rigid fun _ => b

end Central

namespace MarkedSmoothing
variable {K : Hall} {X : SNC K.A} {I : Type}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ} (Z : MarkedSmoothing X z N)
    (E : Z.Split) (dim : ∀ x, X.U.π.rdim x = 1)
    {B : Type} [TopologicalSpace B] (f : C(B,(Sp Z.B.A).pt ℂ))

include dim
theorem split_stable [StiffGeometry] : Stable (X := Z.Z.U) E Z.reg f := by
  obtain ⟨D⟩ := Z.compact_split
  obtain ⟨j,op,co⟩ := Z.split_open D E
  obtain ⟨et,pr⟩ := Z.projective_nodes dim E
  have proper : IsProper (nodes (X := Z.Z.U) E Z.reg).π := IsProjective.isProper _
  apply stable
  · exact SFT.rigid_of_sncAt f Z.Z.j
      (fun _ _ => Z.Z.snc.sncAt _) (fun p => ∀ i, ¬ p i) Z.Z.range
  · exact rigid_split Z.Z.j D E Z.m.transverse f j co.pb Z.m.boundary
      (two_raw (K := Z.B) _ (node E Z.reg ≫ Z.Z.U.π)) proper
  · exact SFT.rigid_of_smooth (X := nodes (X := Z.Z.U) E Z.reg) f

end MarkedSmoothing
end JSP1045.Prym
#print axioms JSP1045.Prym.MarkedSmoothing.split_stable
