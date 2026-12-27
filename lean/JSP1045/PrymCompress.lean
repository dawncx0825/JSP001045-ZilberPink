import JSP1045.PrymCollapseSlide

/-! Change base along an arbitrary pass, even when the smaller base is
contained in a proper closed set. All time-zero sections of the new
chart specialize to the same prescribed section of the old chart. -/
noncomputable section
set_option maxHeartbeats 310000
namespace JSP1045.Prym.FreeBase
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport
open MvPolynomial Function

variable {H J T : Hall} {α : Type} [Finite α]
    {B B' : FreeBase (hallChart H) α}

def Compressible (B : FreeBase (hallChart H) α) : Prop :=
  ∀ {T J : Hall} (g : Pass T H) (j : Hom T B.Y.H), B.x.comp j = g.toHom → j.ψ B.t = 0 →
    ∀ (w : Pass J T) (F : FreeBase (hallChart J) α), F.Centered →
    ∃ (C : FreeBase (hallChart J) α) (d : Hom C.Y.H B.Y.H),
      B.Radial C (g.comp w) d ∧ C.Centered ∧
      ∀ {L : Hall} (p : Hom L C.Y.H), p.ψ C.t = 0 →
        d.comp p = (j.comp w.toHom).comp (C.x.comp p)

theorem PolynomialBase.compressible (h : B.PolynomialBase) : B.Compressible := by
  intro T J g j hj hz w F hf
  let c := w.ψ ∘ j.ψ ∘ B.k
  let G := F.tilt c
  obtain ⟨d,a,b⟩ := h.radial G (g.comp w)
  refine ⟨G,d,a,⟨hf.1,hf.2.tilt _⟩,?_⟩
  intro L p z
  let x := p.ψ.comp G.x.ψ
  have co : p.ψ.comp (G.x.ψ.comp (g.comp w).ψ) =
      (x.comp (w.ψ.comp j.ψ)).comp B.x.ψ := by
    apply RingHom.ext
    intro i
    exact congrArg (fun r => x (w.ψ r)) (RingHom.congr_fun (congrArg Hom.ψ hj.symm) i)
  have eq : p.ψ ∘ splice G.k G.t = (x.comp (w.ψ.comp j.ψ)) ∘ splice B.k B.t := by
    funext i
    cases i with
    | none =>
      change p.ψ G.t = x (w.ψ (j.ψ B.t))
      rw [z,hz,map_zero,map_zero]
    | some i =>
      let P : F.Y.A →+* L.A := p.ψ
      change P (F.x.ψ (c i) + F.t * F.k i) = x (c i)
      change P F.t = 0 at z
      rw [map_add,map_mul,z,zero_mul,add_zero]
      rfl
  apply Hom.ext
  apply RingHom.ext
  intro r
  obtain ⟨q,rfl⟩ := (show Surjective B.coords from h) r
  change p.ψ (d.ψ (B.coords q)) = (x.comp (w.ψ.comp j.ψ)) (B.coords q)
  rw [b,special,coords,map_eval₂Hom,map_eval₂Hom]
  exact eval₂Hom_congr co eq rfl

theorem Compressible.tilt (h : B.Compressible) (c : α → H.A) :
    (B.tilt c).Compressible := by
  intro T J g j hj hz w F hf
  obtain ⟨C,d,a,k,close⟩ := h g j hj hz w F hf
  refine ⟨C.tilt ((g.comp w).ψ ∘ c),d,⟨a.base,a.time,fun i => ?_⟩,
    ⟨k.1,k.2.tilt _⟩,close⟩
  change d.ψ (B.x.ψ (c i) + B.t * B.k i) = C.x.ψ ((g.comp w).ψ (c i)) + C.t * C.k i
  rw [map_add,map_mul,a.time,a.free]
  exact congrArg (· + C.t * C.k i) (RingHom.congr_fun (congrArg Hom.ψ a.base.symm) _)

theorem Compressible.inlet (h : B.Compressible) {l : Hom B'.Y.H B.Y.H} {r : B.Y.A}
    (hl : l.Inlet r) (x : B'.x = B.x.comp l) (t : B'.t = l.ψ B.t)
    (k : B'.k = l.ψ ∘ B.k) : B'.Compressible := by
  intro T J g j hj hz w F hf
  obtain ⟨C,d,a,b,close⟩ := h g (l.comp j)
    (by rw [← Hom.comp_assoc,← x,hj]) (by rw [Hom.comp_ψ,RingHom.comp_apply,← t,hz]) w F hf
  have face (p : Hom J C.Y.H) (z : p.ψ C.t = 0) : IsUnit (p.ψ (d.ψ r)) := by
    have eq := RingHom.congr_fun (congrArg Hom.ψ (close p z)) r
    exact eq.symm ▸ hl.unit.map ((j.comp w.toHom).comp (C.x.comp p)).ψ
  obtain ⟨D,u,hu,cx,ct,ck⟩ := C.restrict (d.ψ r) face
  obtain ⟨d',hd⟩ := hl.factor (d.comp u) hu.unit
  have eq (r : B.Y.A) : d'.ψ (l.ψ r) = u.ψ (d.ψ r) :=
    RingHom.congr_fun (congrArg Hom.ψ hd) r
  refine ⟨D,d',⟨?_,?_,?_⟩,⟨b.1.inlet hu ct,b.2.inlet hu cx ct ck⟩,?_⟩
  · rw [x,cx,Hom.comp_assoc,hd,← Hom.comp_assoc B.x,← a.base,Hom.comp_assoc]
  · rw [t,eq,a.time,ct]
  · intro i
    rw [k,ck,Function.comp_apply,Function.comp_apply,eq,a.free]
  intro L p z
  let := l.ψ.toAlgebra
  have := hl.away
  apply Hom.ext
  apply IsLocalization.ringHom_ext (Submonoid.powers r)
  have c := close (u.comp p) (by rw [Hom.comp_ψ,RingHom.comp_apply,← ct,z])
  have q : l.comp (d'.comp p) = l.comp ((j.comp w.toHom).comp (D.x.comp p)) := by
    rw [← Hom.comp_assoc,hd,Hom.comp_assoc,c,cx]
    simp only [Hom.comp_assoc]
  exact congrArg Hom.ψ q

end JSP1045.Prym.FreeBase
#print axioms JSP1045.Prym.FreeBase.PolynomialBase.compressible
#print axioms JSP1045.Prym.FreeBase.Compressible.inlet
