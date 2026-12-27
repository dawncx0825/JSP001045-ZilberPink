import JSP1045.PrymDivAnnulus

/-! On the two boundary collars of a smoothing annulus, every
anti-invariant degree-one class extends through the annulus. -/
noncomputable section
set_option maxHeartbeats 150000
namespace JSP1045.Prym.RingBand
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval
open Set

variable {A : Set ℂ} {a r R : ℝ} {t : ℂ}

private lemma sides (ha : 0 < a) (ht' : ‖t‖ < a^2) (f : C(A,A))
    (hf : ∀ z, (f z).val = t / z.val) {s : Set A}
    (hs : s = {z : A | a ≤ ‖z.val‖ ∨ a ≤ ‖(f z).val‖})
    {z : s} (p : Path z z) : (∀ u, a ≤ ‖(p u).val.val‖) ∨ (∀ u, a ≤ ‖(f (p u).val).val‖) := by
  have split (w : s) : a ≤ ‖w.val.val‖ ∨ a ≤ ‖(f w.val).val‖ := by
    exact hs.le w.prop
  have sep (w : s) : a ≤ ‖w.val.val‖ ↔ ‖(f w.val).val‖ < a := by
    refine ⟨fun e => ?_,fun e => (split w).resolve_right (not_le.mpr e)⟩
    rw [hf,norm_div,div_lt_iff₀ (ha.trans_le e)]
    exact ht'.trans_le (by rw [pow_two]; exact mul_le_mul_of_nonneg_left e ha.le)
  let U := {u : I | a ≤ ‖(p u).val.val‖}
  have cl : IsClosed U := isClosed_le continuous_const
    (continuous_subtype_val.comp (continuous_subtype_val.comp p.continuous)).norm
  have op : IsOpen U := by
    rw [show U = {u : I | ‖(f (p u).val).val‖ < a} from Set.ext fun u => sep (p u)]
    exact isOpen_lt (continuous_subtype_val.comp
      (f.continuous.comp (continuous_subtype_val.comp p.continuous))).norm continuous_const
  by_cases n : U.Nonempty
  · exact Or.inl fun u => show u ∈ U from IsClopen.eq_univ ⟨cl,op⟩ n ▸ mem_univ u
  · exact Or.inr fun u => (split (p u)).resolve_left (fun e => n ⟨u,e⟩)

theorem collar (hr : 0 < r) (hra : r < a) (haR : a < R)
    (he : A = {z | r < ‖z‖ ∧ ‖z‖ < R}) (ht : t ≠ 0) (ht' : ‖t‖ < a^2)
    (f : C(A,A)) (hf : ∀ z, (f z).val = t / z.val) {s : Set A}
    (hs : s = {z : A | a ≤ ‖z.val‖ ∨ a ≤ ‖(f z).val‖}) (m : MapsTo f s s)
    (x : cohom ℚ s 1) (h : pullH ℚ (subMap f m) 1 x = -x) :
    x ∈ Set.range (pullH ℚ (subVal s) 1) := by
  let B := {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ < R}
  have ib (z : B) : z.val ∈ A := he.ge ⟨hra.trans_le z.prop.1,z.prop.2⟩
  let i : C(B,A) := ⟨fun z => ⟨z.val,ib z⟩,continuous_subtype_val.subtype_mk ib⟩
  have js (z : B) : i z ∈ s := hs.ge (Or.inl z.prop.1)
  let j : C(B,s) := ⟨fun z => ⟨i z,js z⟩,i.continuous.subtype_mk js⟩
  obtain ⟨y,hy⟩ := (narrow hr.le hra haR he (B := B) rfl i (fun _ => rfl)).2 (pullH ℚ j 1 x)
  let w := pullH ℚ (subVal s) 1 y
  have hw : pullH ℚ (subMap f m) 1 w = -w := by
    dsimp only [w]
    rw [← pullH_comp_apply, show (subVal s).comp (subMap f m) = f.comp (subVal s) from rfl,
      pullH_comp_apply,exchange hr (hra.trans haR) he ht f hf,map_neg]
  have eq : pullH ℚ j 1 w = pullH ℚ j 1 x := by
    dsimp only [w]
    rw [← pullH_comp_apply]
    exact hy
  have outer {z : s} (p : Path z z) (hp : ∀ u, a ≤ ‖(p u).val.val‖) :
      loopValue p w = loopValue p x := by
    have mem (u : I) : (p u).val.val ∈ B := by
      exact ⟨hp u,(he.le (p u).val.prop).2⟩
    let l : B := ⟨z.val.val,by simpa using mem 0⟩
    let q : Path l l := ⟨⟨fun u => ⟨_,mem u⟩,
      (continuous_subtype_val.comp (continuous_subtype_val.comp p.continuous)).subtype_mk mem⟩,
      Subtype.ext (congrArg (fun z : s => z.val.val) p.source),
      Subtype.ext (congrArg (fun z : s => z.val.val) p.target)⟩
    rw [loopValue_congr (p := p) (q := q.map j.continuous) (fun _ => rfl),
      ← loopValue_pull,← loopValue_pull]
    exact congrArg (loopValue q) eq
  refine ⟨y,loopValue_ext fun z p => ?_⟩
  change loopValue p w = loopValue p x
  rcases sides (hr.trans hra) ht' f hf hs p with l | r'
  · exact outer p l
  · have a := outer (p.map (subMap f m).continuous) r'
    rw [← loopValue_pull,← loopValue_pull,← pullH_apply,← pullH_apply,hw,h,map_neg,map_neg] at a
    exact neg_injective a

end JSP1045.Prym.RingBand
#print axioms JSP1045.Prym.RingBand.collar
