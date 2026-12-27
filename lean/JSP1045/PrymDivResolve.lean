import JSP1045.PrymDivLowGlue

/-! Lift a degree-one derived class locally through a quasi-isomorphism,
and lift the actual overlapping primitive in degree zero. -/
noncomputable section
set_option maxHeartbeats 125000
namespace JSP1045.Prym.Graph
open OAI.NumberTheory.Transcendence Cx
attribute [local irreducible] Cx.Hom.H
variable {A B : Cx} {f : A ⟶ₖ B}

theorem resolve (e : f.Qiso) (x : B.E 1) (hx : B.Cycle x) :
    ∃ (u : A.E 1) (p : B.E 0), A.Cycle u ∧ B.d rfl p = f.f 1 u - x := by
  obtain ⟨y,hy⟩ := (e 1).2 (B.cl x)
  obtain ⟨u,hu,rfl⟩ := Cx.cl_surj y
  rw [Cx.Hom.H_cl _ hu] at hy
  obtain ⟨p,hp⟩ := ((Cx.cl_eq_cl (hu.map f) hx).mp hy).exists_d_eq
    (show (0 : ℤ) + 1 = 1 from rfl)
  exact ⟨u,p,hu,hp⟩

theorem resolve_zero (e : f.Qiso) (lo : B.IsGE 0)
    (x : A.E 1) (hx : A.Cycle x) (p : B.E 0) (hp : B.d rfl p = f.f 1 x) :
    ∃ u : A.E 0, A.d rfl u = x ∧ f.f 0 u = p := by
  have b : A.Bdry x := by
    apply (Cx.cl_eq_zero hx).mp
    apply (e 1).1
    rw [map_zero,Cx.Hom.H_cl _ hx,← hp,Cx.cl_d]
  obtain ⟨u,rfl⟩ := b.exists_d_eq (show (0 : ℤ) + 1 = 1 from rfl)
  let q := p - f.f 0 u
  have hq : B.Cycle q := by
    apply (Cx.cycle_iff (show (0 : ℤ) + 1 = 1 from rfl) _).2
    rw [show q = p - f.f 0 u from rfl,map_sub,hp,Cx.Hom.comm,sub_self]
  obtain ⟨a,ha⟩ := (e 0).2 (B.cl q)
  obtain ⟨v,hv,rfl⟩ := Cx.cl_surj a
  rw [Cx.Hom.H_cl _ hv] at ha
  obtain ⟨w,hw⟩ := ((Cx.cl_eq_cl (hv.map f) hq).mp ha).exists_d_eq
    (show (-1 : ℤ) + 1 = 0 from rfl)
  rw [(lo (-1) (by decide)).elim w 0,map_zero] at hw
  have he := sub_eq_zero.mp hw.symm
  refine ⟨v+u,?_,?_⟩
  · rw [map_add,(Cx.cycle_iff (show (0 : ℤ) + 1 = 1 from rfl) _).mp hv]
    exact zero_add _
  · rw [map_add,he,show q = p - f.f 0 u from rfl,sub_add_cancel]

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.resolve
#print axioms JSP1045.Prym.Graph.resolve_zero
