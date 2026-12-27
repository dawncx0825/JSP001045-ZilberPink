import JSP1045.SemiHodge

/-! A rational translate of subgroup periods gives a stable affine
coset in the marked frame. The chosen lift lies in Deligne bidegree (0,0). -/

noncomputable section
namespace JSP1045

open OAI.NumberTheory.Transcendence.Groups Matrix Module
variable {n : Type} {V : Type} [AddCommGroup V] [Module ℂ V]

namespace HomologyPeriods

def withUnit (x : n → ℂ) : Option n → ℂ := fun i => i.elim 1 x

theorem withUnit_add (b x : n → ℂ) :
    withUnit (b+x) = withUnit b + incl x := by
  funext i
  cases i
  · exact (add_zero _).symm
  · rfl

theorem withUnit_rat {b : n → ℂ} (hb : IsRationalPoint ℚ b) :
    IsRationalPoint ℚ (withUnit b) := by
  intro σ hs
  funext i
  cases i with
  | none => exact map_one σ
  | some i => exact congrFun (hb σ hs) i

theorem withUnit_coset {S : Submodule ℂ (n → ℂ)} (hs : DefinedOver ℚ (SetLike.coe S))
    {b x : n → ℂ} (hb : IsRationalPoint ℚ b) (hx : x ∈ S) :
    DefinedOver ℚ {v | v - withUnit (b+x) ∈ S.map incl} := by
  intro σ hσ v hv
  obtain ⟨y,hy,he⟩ := hv
  have eq : v = incl y + withUnit b + incl x := by
    rw [he, withUnit_add, add_assoc, sub_add_cancel]
  refine ⟨twist σ y + twist σ x - x, sub_mem (add_mem (hs σ hσ hy) (hs σ hσ hx)) hx, ?_⟩
  rw [eq, twist_add, twist_add, withUnit_rat hb σ hσ, twist_incl, twist_incl,
    withUnit_add, map_sub, map_add]
  abel

variable [Fintype n] [DecidableEq n] (P : HomologyPeriods n V)

theorem incl_piece (u : V) (i : ℤ × ℤ) :
    (P.base.piece i).map incl ≤ (P.markedMHS u).piece i :=
  map_delignePiece_le (W' := P.W) (F' := P.F u) (G' := fun q => conjSub (P.F u q)) incl
    (fun w => Submodule.map_le_iff_le_comap.mpr (congrFun P.W_restrict w).ge)
    (fun p => Submodule.map_le_iff_le_comap.mpr (congrFun (P.F_restrict u) p).ge)
    (fun q => Submodule.map_le_iff_le_comap.mpr (congrFun (P.F_restrict_conj u) q).ge) i

theorem action_incl (u : V) (t : HT) (x : n → ℂ) :
    ((P.markedMHS u).action t).val *ᵥ incl x = incl ((P.base.action t).val *ᵥ x) := by
  induction x using P.base.induction with
  | piece i x hx =>
    rw [(P.markedMHS u).action_mulVec t (P.incl_piece u i (Submodule.mem_map_of_mem hx)),
      P.base.action_mulVec t hx, map_smul]
  | add x y hx hy => rw [map_add, mulVec_add, mulVec_add, map_add, hx, hy]

theorem fixed_of_star {u : V} {e : Option n → ℂ}
    (he : e ∈ (P.markedMHS u).F 0)
    (hs : e - star e ∈ (P.markedMHS u).W (-2)) (t : HT) :
    ((P.markedMHS u).action t).val *ᵥ e = e := by
  let M := P.markedMHS u
  have hw : M.W 0 = ⊤ := by simp [M, markedMHS, W]
  have hp : e ∈ M.piece (0,0) := by
    have htail : M.W (-2) ≤ deligneTail M.W (fun q => conjSub (M.F q)) 0 0 := by
      refine le_trans ?_ ((le_deligneTail _ _ (-2) 0).trans
        (deligneTail_mono_left (by decide) 0))
      change M.W (-2) ≤ M.W (-2) ⊓ conjSub (M.F (-1))
      rw [P.markedMHS_F_low, OrderIso.map_top, inf_top_eq]
    refine ⟨⟨show e ∈ M.W 0 by rw [hw]; trivial, he⟩, Submodule.mem_sup.mpr
      ⟨star e,⟨show star e ∈ M.W 0 by rw [hw]; trivial, ?_⟩,e - star e, htail hs,
        add_sub_cancel ..⟩⟩
    change star (star e) ∈ M.F 0
    rwa [star_star]
  simpa [hodgeChar_apply] using M.action_mulVec t hp

end HomologyPeriods

open HomologyPeriods

namespace SemiPeriods

variable {A : Type} [AddCommGroup A] [Module ℂ A]
  [Fintype n] [DecidableEq n] [FiniteDimensional ℂ V] [FiniteDimensional ℂ A]
  [Module ℝ V] [IsScalarTower ℝ ℂ V] [Module ℝ A] [IsScalarTower ℝ ℂ A]
  {D : SemiPeriods n V A}

omit [DecidableEq n] in
theorem mem_tor_of_zero {x : n → ℂ}
    (hx : D.pv x = 0) (hs : D.pv (star x) = 0) : x ∈ D.tor := by
  have h : D.period x ∈ D.tor.map D.period := by
    rw [D.tor_image]
    exact LinearMap.mem_ker.mpr hx
  obtain ⟨t,ht,pt⟩ := h
  have he : x = t := sub_eq_zero.mp (D.zero_of_both
    (by rw [map_sub,pt,sub_self])
    (by rw [star_sub,map_sub,hs,D.tor_zero (D.tor_star ht),sub_self]))
  exact he.symm ▸ ht

variable {S : Submodule ℂ (n → ℂ)} {L : Submodule ℂ V}

/-- A logarithm differing from a rational period by a subgroup direction
has a lift into the corresponding rational affine coset. -/
theorem SubPeriods.mark_lift (h : D.SubPeriods S L)
    {u : V} {b : n → ℂ} (hb : IsRationalPoint ℚ b) (hu : u - D.period b ∈ L) :
    ∃ (e : Option n → ℂ) (K : Submodule ℂ (Option n → ℂ)),
      e ∈ (D.homology.markedMHS u).F 0 ∧ pr e = 1 ∧
      K ≤ L.comap (markedTheta D.homology.projPeriod pr u) ∧
      DefinedOver ℚ {v | v - e ∈ K} ∧
      ∀ t v, v - e ∈ K → ((D.homology.markedMHS u).action t).val *ᵥ v - e ∈ K := by
  obtain ⟨x,hx,px,sx⟩ := h.lift hu (Submodule.mem_map_of_mem hu)
  let e := withUnit (b+x)
  have he : e ∈ (D.homology.markedMHS u).F 0 := by
    rw [markedMHS_F_zero, LinearMap.mem_ker, markedTheta_apply]
    change D.period (b+x) - (1 : ℂ) • u = 0
    rw [map_add,px,add_sub_cancel,one_smul,sub_self]
  have ht : x - star x ∈ D.tor := by
    have hx' : D.pv x = D.proj (u - D.period b) := congrArg D.proj px
    exact mem_tor_of_zero (by rw [map_sub,hx',sx,sub_self])
      (by rw [star_sub,star_star,map_sub,sx,hx',sub_self])
  have hw : e - star e ∈ (D.homology.markedMHS u).W (-2) := by
    change e - star e ∈ D.tor.map incl
    refine ⟨_,ht,?_⟩
    have hr : star (withUnit b) = withUnit b :=
      withUnit_rat hb Complex.conjAe.toRingEquiv (.rat _)
    rw [show e = _ from withUnit_add b x, star_add, hr, star_incl, map_sub]
    abel
  refine ⟨e,S.map incl,he,rfl,?_,withUnit_coset h.rat hb hx,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    change D.period y - (0 : ℂ) • u ∈ L
    rw [zero_smul,sub_zero]
    exact h.period_mem hy
  · rintro t v ⟨y,hy,eq⟩
    refine ⟨_,h.stable t hy,?_⟩
    rw [← D.homology.action_incl u, eq, mulVec_sub, D.homology.fixed_of_star he hw]

end SemiPeriods
end JSP1045

#print axioms JSP1045.SemiPeriods.SubPeriods.mark_lift
