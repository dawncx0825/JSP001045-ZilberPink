import JSP1045.PinkCoverModel
import JSP1045.PinkCompactLift

/-! Restriction of coordinate data to a smaller level. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology OAI.AlgebraicGeometry.ZilberPink AG Pink
open OAI.NumberTheory.Transcendence Groups Analytic
variable {D : Datum} {J K : D.Level}

/-- Two sheets meeting each other have the same image. Index once by each
image and choose a representative of it. -/
private theorem sheet_reindex {I : Type} [Finite I] (J : D.Level)
    (a : I → D.P.af) (x : I → D.X)
    (cover : ∀ z, ∃ i u, sheet J (a i) (x i) u = z) :
    ∃ (R : Type) (_ : Finite R) (r : R → I),
      (∀ z, ∃ i u, sheet J (a (r i)) (x (r i)) u = z) ∧
      ∀ i j u v, sheet J (a (r i)) (x (r i)) u = sheet J (a (r j)) (x (r j)) v → i = j := by
  let S := fun i => range (sheet J (a i) (x i))
  have eq (i) (z) (hz : z ∈ S i) : S i = connectedComponent z := by
    have : ConnectedSpace ↥(connectedComponent (x i)) := (PointedDomain.mk D (x i)).connected
    have cl : IsClopen (S i) := ⟨sheet_closed J (a i) (x i),(sheet_open J (a i) (x i)).isOpen_range⟩
    exact Set.Subset.antisymm
      ((isConnected_range (sheet_continuous J (a i) (x i))).2.subset_connectedComponent hz)
      (cl.connectedComponent_subset hz)
  choose r hr using (fun s : ↥(range S) => s.property)
  refine ⟨↥(range S),inferInstance,r,?_,?_⟩
  · intro z
    obtain ⟨i,u,e⟩ := cover z
    refine ⟨⟨S i,mem_range_self i⟩,?_⟩
    change z ∈ S _
    rw [hr]
    exact ⟨u,e⟩
  · intro i j u v e
    apply Subtype.ext
    rw [← hr i,← hr j]
    exact (eq _ _ ⟨u,e⟩).trans (eq _ _ ⟨v,rfl⟩).symm

theorem pull_coordinates (A : Coordinates D K) (h : J.val ≤ K.val) :
    ∃ B : Coordinates D J, ∃ e : B.target ≃ A.target, IsoMorph e ∧
      ∀ a x, e (B.f (proj D J a x)) = A.f (proj D K a x) := by
  obtain ⟨T,hT⟩ := finite_sheets h
  let I := A.I × ↥T
  let a (i : I) := A.a i.1 * i.2.val.val
  let x (i : I) := A.x i.1
  have cover : ∀ z, ∃ i u, sheet J (a i) (x i) u = z := by
    intro z
    obtain ⟨i,u,e⟩ := A.cover (forgetLevel h z)
    have hz : z ∈ forgetLevel h ⁻¹' {proj D K (A.a i) u.val} := e.symm
    rw [hT] at hz
    obtain ⟨t,ht,et⟩ := hz
    exact ⟨(i,⟨t,ht⟩),u,et⟩
  have base (i : I) (u : A.domain i.1) :
      forgetLevel h (sheet J (a i) (x i) u) = A.s i.1 u := by
    change proj D K (A.a i.1 * i.2.val.val) u.val = proj D K (A.a i.1) u.val
    exact (proj_eq K ..).mpr ⟨1,by simp,by simp⟩
  have same (i : I) :
      (fun u : A.domain i.1 => (A.f ∘ forgetLevel h) (proj D J (a i) u.val)) =
        (fun u : A.domain i.1 => A.f (proj D K (A.a i.1) u.val)) :=
    funext fun u => congrArg A.f (base i u)
  obtain ⟨R,fin,r,hr,dis⟩ := sheet_reindex J a x cover
  refine ⟨{ target := A.target, varInst := A.varInst, smooth := A.smooth, qp := A.qp
            f := A.f ∘ forgetLevel h
            I := R, finite := fin, a := a ∘ r, x := x ∘ r
            cover := hr, disjoint := dis
            immersion := ?_, proper := ?_, dimension := ?_ },
          Equiv.refl _,IsoMorph.mk Morph.id Morph.id (fun _ => rfl) (fun _ => rfl),
          fun _ _ => rfl⟩
  · intro j u
    exact (same (r j)).symm ▸ A.immersion (r j).1 u
  · intro j C hc
    let i := r j
    obtain ⟨L,cL,rep⟩ := A.proper i.1 C hc
    have co : IsCompact (A.s i.1 '' L) := cL.image (sheet_continuous ..)
    obtain ⟨W,cW,hw⟩ := compact_lift J (a i) (x i) _ ((forget_all_proper h).isCompact_preimage co)
    refine ⟨W,cW,fun u hu => hw u ?_⟩
    change A.f (forgetLevel h (sheet J (a i) (x i) u)) ∈ C at hu
    rw [base] at hu
    obtain ⟨v,hv,ev⟩ := rep u hu
    exact ⟨v,hv,ev.trans (base i u).symm⟩
  · intro j
    exact (same (r j)).symm ▸ A.dimension (r j).1

#print axioms pull_coordinates
end JSP1045.PinkBridge
