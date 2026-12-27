import JSP1045.PrymFactorKernel
import JSP1045.PrymPrincipalPath
import JSP1045.PrymPrincipalSails
import JSP1045.PrymDivFactorPass
import JSP1045.PrymDivFactorExists

/-! An arithmetic scalar twist trivial on analytic paths extends
across a principal localization. This lets a comparison constructed
away from the central section be corrected by a twist on the whole
base, without a sign condition or any extension of auxiliary frames. -/
noncomputable section
set_option maxHeartbeats 220000
namespace JSP1045.Prym.Factor
open Function Set OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
local notation "K" => ℚ_[2]
local notation "R" => ℤ_[2]

variable {J H : Hall} {f : Pass J H} {s : J.Mark}

private lemma descend {G M : Type*} [Group G] [Group M] [TopologicalSpace G]
    [TopologicalSpace M] [CompactSpace G] [T2Space M]
    (q : G →* M) (c : Continuous q) (sq : Surjective q)
    (a : G →* Rˣ) (b : Continuous a) (h : ∀ x, q x = 1 → a x = 1) :
    ∃ r : M →* K, Continuous r ∧ ∀ x, r (q x) = algebraMap R K (a x).val := by
  let p : M → Rˣ := a ∘ invFun q
  have d (x) : p (q x) = a x := by
    have v := h (invFun q (q x) * x⁻¹) (by rw [map_mul,map_inv,invFun_eq (sq _),mul_inv_cancel])
    rw [map_mul,map_inv,mul_inv_eq_one] at v
    exact v
  let m : M →* Rˣ := {
    toFun := p
    map_one' := by rw [← q.map_one,d,a.map_one]
    map_mul' := by
      intro x y
      obtain ⟨u,rfl⟩ := sq x
      obtain ⟨v,rfl⟩ := sq y
      rw [← q.map_mul,d,d,d,a.map_mul]
  }
  have cm : Continuous m :=
    (c.isClosedMap.isQuotientMap c sq).continuous_iff.mpr (b.congr fun x => (d x).symm)
  refine ⟨(algebraMap R K).toMonoidHom.comp (Units.coeHom R |>.comp m),?_,?_⟩
  · have E : Continuous (fun r : M => (m r).val) := Units.continuous_val.comp cm
    exact (show Continuous (fun r : R => (r : K)) from continuous_subtype_val).comp E
  · exact fun x => congrArg (fun t : Rˣ => algebraMap R K t.val) (d x)

lemma by_loop {A B : Factor J} (x : J.Pt) (h : ∀ r : J.Route x x, A.tr r = B.tr r) :
    A = B := by
  apply Factor.ext
  intro y z r
  let u := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y)
  let v := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath z x)
  simpa only [A.trans,B.trans,A.sail,B.sail,mul_one,one_mul] using
    h (((J.sail u).trans r).trans (J.sail v))

theorem extend_principal (D : Factor J) (hf : f.Principal) :
    ∃ C : Factor H, C.pull f.toHom = D := by
  obtain ⟨s,hs⟩ := J.dense_loc_injective.nonempty
  let x := J.loc s
  let y := H.loc (f.lift s)
  let q : J.Route x x →* H.Route y y := {
    toFun := f.sendLift s s
    map_one' := by
      have b := f.toHom.send_dock (f.loc_lift s).symm (f.loc_lift s).symm rfl
      rw [J.dock_rfl,H.dock_rfl] at b
      exact b
    map_mul' := fun r t => f.toHom.send_trans _ (f.loc_lift s).symm _ t r
  }
  let a : J.Route x x →* Rˣ :=
    { toFun := D.tr, map_one' := by simpa using! D.sail (.refl x),
      map_mul' := fun r t => D.trans t r }
  have ker (r) (hr : q r = 1) : a r = 1 := by
    obtain ⟨σ,w,rfl⟩ := J.via_full hs hs r
    change f.sendLift s s (J.via σ.toRingHom w) = 1 at hr
    have hr' := (f.toHom.send_via (f.loc_lift s).symm (f.loc_lift s).symm σ.toRingHom w).symm.trans hr
    have cls : IsClosed {r : J.Route x x | D.tr r = 1} :=
      isClosed_eq (D.cont _ _) continuous_const
    exact closure_minimal (by rintro _ ⟨p,rfl⟩; exact D.sail p) cls (trivial_closure hr' w)
  obtain ⟨ρ,c,h⟩ := descend q (f.toHom.continuous_send (f.loc_lift s).symm (f.loc_lift s).symm) (principal_loops hf hs)
    a (D.cont _ _) ker
  have sail (p : Path.Homotopic.Quotient y y) : ρ (H.sail p) = 1 := by
    obtain ⟨u,e⟩ := principal_sails hf s s p
    have eq : q (J.sail u) = H.sail p := by
      suffices ∀ (z : H.Pt) (d : f.pt x = z) (p : Path.Homotopic.Quotient z z),
          u.map f.pt ≍ p → f.toHom.send d d (J.sail u) = H.sail p from
        this y (f.loc_lift s).symm p e
      rintro _ rfl p k
      rw [← eq_of_heq k,Hom.send_sail]
    rw [← eq,h]
    change algebraMap R K (D.tr (J.sail u)).val = 1
    rw [D.sail,Units.val_one,map_one]
  obtain ⟨C,e⟩ := Factor.of_loop (H := H) y ρ c sail
  refine ⟨C,by_loop x fun r => ?_⟩
  have t := (e _).trans (h r)
  have j : C.tr (f.sendLift s s r) = D.tr r := Units.ext (Subtype.ext t)
  exact (C.send_val f.toHom (f.loc_lift s).symm (f.loc_lift s).symm r).symm.trans j

end JSP1045.Prym.Factor
#print axioms JSP1045.Prym.Factor.extend_principal
