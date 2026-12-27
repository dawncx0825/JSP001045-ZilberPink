import JSP1045.PinkPureOne
import JSP1045.PinkGrowthDilation
import JSP1045.PinkGrowthOrbit

/-! In a pure prime domain the whole descent is one positive imaginary
translation. The point, the direction and the short spaces are retained
in the same ambient rational Lie algebra at every step. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink Pink
open OAI.NumberTheory.Transcendence Groups Matrix Set Module
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Matrix.Norms.Operator InnerProductSpace

variable {G : QGrp} {ι : Type} [Fintype ι] {h : Hodge G} (A : AtHodge h)

def Travel (h : Hodge G) (g y : G.pts ℝ) (v : RealLie G) :=
  g.val⁻¹ * y.val ∈ warm (G.pts ℝ) ∧
  ∃ k ∈ h.dawn, g.val = G.ex (Complex.I • v.val) * y.val * k

lemma Travel.trans {g y z : G.pts ℝ} {v w : RealLie G}
    (t : Travel h g y v) (u : Travel h y z w) (c : ⁅v,w⁆ = 0) :
    Travel h g z (v+w) := by
  obtain ⟨lt,s,hs,e⟩ := t
  obtain ⟨lu,r,hr,d⟩ := u
  refine ⟨by simpa [mul_assoc] using (warm (G.pts ℝ)).mul_mem lt lu,r*s,h.dawn.mul_mem hr hs,?_⟩
  have b : Commute v.val.val w.val.val := sub_eq_zero.mp
    (show v.val.val * w.val.val - w.val.val * v.val.val = 0 from
      congrArg (fun z : RealLie G => z.val.val) c)
  change _ = G.ex (Complex.I • (v.val+w.val)) * _ * _
  rw [smul_add,G.ex_add _ _ ((b.smul_left Complex.I).smul_right Complex.I),e,d]
  simp only [mul_assoc]

def halve (g : G.pts ℝ) (e : RealLie G) : G.pts ℝ :=
  g * ⟨_,G.steam_clear.ex (G.clear.smul_mem (-Real.log 2) (⁅e,A.x⁆ : RealLie G).property)⟩

lemma halve_val (g : G.pts ℝ) (e : RealLie G) :
    (halve A g e).val = g.val * G.ex (-Real.log 2 • (⁅e,A.x⁆).val) := rfl

lemma halve_travel (g : G.pts ℝ) (e : RealLie G) (b : ⁅⁅e,A.x⁆,e⁆ = e) :
    Travel h g (halve A g e) ((1/2 : ℝ) • (move g).symm e) := by
  let E := e.val
  let H := (⁅e,A.x⁆).val
  let t := ((-Real.log 2 : ℝ) : ℂ)
  let d := G.ex (t • (H - Complex.I • E))
  have ex := factor_ex (show ⁅H,E⁆ = E from congrArg Subtype.val b) t
  have et : Complex.exp t = 1 / 2 := by
    rw [← Complex.ofReal_exp,Real.exp_neg,Real.exp_log (by norm_num)]
    norm_num
  have u : G.ex (Complex.I • ((1/2:ℝ) • E)) * G.ex (t • H) = d := by
    rw [ex,et,← Complex.coe_smul,smul_smul,← mul_assoc,← G.ex_add_scalar]
    push_cast
    rw [show Complex.I * (1/2) + Complex.I * (1/2-1) = 0 by ring,zero_smul,G.ex_zero,one_mul]
  have wh : g.val⁻¹ * (halve A g e).val ∈ warm (G.pts ℝ) := by
    rw [halve_val,inv_mul_cancel_left]
    exact G.steam_clear.heated.ex (G.clear.smul_mem _ (⁅e,A.x⁆ : RealLie G).property)
  refine ⟨wh,d⁻¹,h.dawn.inv_mem (h.ex_dawn (h.day.smul_mem _ (A.day _))),?_⟩
  have ad : ((move g).symm e).val = G.ad g.val E := by
    change G.ad (g.val⁻¹)⁻¹ E = _
    rw [inv_inv]
  rw [halve_val]
  change _ = G.ex (Complex.I • ((1/2:ℝ) • ((move g).symm e).val)) *
    (g.val * G.ex ((-Real.log 2) • H)) * _
  rw [ad,← Complex.coe_smul,← map_smul,← map_smul,G.ex_ad,
    ← Complex.coe_smul (-Real.log 2)]
  rw [← Complex.coe_smul] at u
  simp only [mul_assoc,inv_mul_cancel_left] 
  rw [← mul_assoc _ (G.ex (t • H)),u,mul_inv_cancel,mul_one]

def place (g : G.pts ℝ) := (move g).symm A.x
def weight (g : G.pts ℝ) (v : RealLie G) := ‖A.J (move g v)‖

lemma advancing (g : G.pts ℝ) (e : RealLie G) (v : RealLie G)
    (h : ⁅⁅e,A.x⁆,move g v⁆ = move g v) :
    move (halve A g e) v = (2:ℝ) • move g v := by
  have q := move_transport A g e 0 (halve A g e) (by simp [halve_val]) v
  let f := adjointFlow A.J
  change _ = f.run ⁅e,A.x⁆ (Real.log 2) (f.run e (-0) (move g v)) at q
  rw [q,neg_zero,f.start,f.scale (a := 1) (by rw [h,one_smul]),
    one_mul,Real.exp_log (by norm_num)]

lemma shifting (g : G.pts ℝ) (e : RealLie G) (v : RealLie G)
    (h : ⁅⁅e,A.x⁆,move g v⁆ = move g v) :
    ((move g).trans (move (halve A g e)).symm) v = (1/2 : ℝ) • v := by
  apply (move (halve A g e)).injective
  change move (halve A g e) ((move (halve A g e)).symm (move g v)) = move (halve A g e) _
  rw [LieEquiv.apply_symm_apply,map_smul,advancing A _ _ _ h,
    smul_smul,show (1/2:ℝ) * 2 = 1 by norm_num,one_smul]

variable (b : LieFrame G ι)

lemma absolute_cut (g : G.pts ℝ) {C u : ℝ} (hc : 1 ≤ C) (hu : 0 < u) :
    (cut (b.grid : Set (RealLie G)) (weight A g) C u).map (move g).toLinearEquiv.toLinearMap =
      cut (move g '' (b.grid : Set (RealLie G))) (fun v => ‖A.J v‖) C u :=
  cut_map (move g) hc hu (fun _ => ⟨fun h => ⟨_,h,rfl⟩,by rintro ⟨w,hw,e⟩; exact (move g).injective e ▸ hw⟩)
    (fun _ => rfl)

theorem folding (nc : ¬ G.CompactType) {size : G.pts ℝ → ℝ} (u : Shortest b A size) :
    ∃ C τ, 1 ≤ C ∧ Folding (b.grid : Set (RealLie G))
      (weight A) (place A) size (Travel h) C τ := by
  have := b.index_nonempty nc
  have n : 0 < finrank ℝ (Eucl (RealLie G)) := by
    rw [← A.J.finrank_eq,finrank_eq_card_basis b.e]
    exact Fintype.card_pos
  obtain ⟨B,hb,br,-⟩ := A.bound
  obtain ⟨D,hd,dual⟩ := b.uniformDual A
  let K := ‖A.J A.x‖
  let C := max (max 2 B) (max (6 * D * (finrank ℝ (Eucl (RealLie G)) : ℝ)^2)
    (Real.exp ((B * (B * (2*K) * K)) * Real.log 2) * 2))
  have hc : 2 ≤ C := le_max_of_le_left (le_max_left ..)
  have hc' : 1 ≤ C := by linarith
  have cp : 0 < C := by linarith
  have t : 0 < threshold C (finrank ℝ (RealLie G)) :=
    cp.trans_le (threshold_mono hc' (Nat.zero_le _))
  refine ⟨C,1 / (C * threshold C (finrank ℝ (RealLie G)) ^ 2),hc',
    ⟨by positivity,u.2.1,fun g => ⟨by simp,1,h.dawn.one_mem,by simp⟩,?_⟩⟩
  intro g r hr lo thin
  have mn : ∀ v ∈ move g '' (b.grid : Set (RealLie G)), v ≠ 0 → r ≤ ‖A.J v‖ := by
    rintro _ ⟨v,hv,rfl⟩ ne
    exact lo.trans ((u.2.2 g).2 v hv (fun e => ne (by rw [e,map_zero])))
  have d := (lt_div_iff₀' (by positivity)).mp thin
  obtain ⟨e,ax,hx⟩ := (adjointFlow A.J).retain A.metric A.square (le_refl K) hb hd hc
    (le_max_of_le_left (le_max_right ..)) (le_max_of_le_right (le_max_left ..))
    (le_max_of_le_right (le_max_right ..)) (b.moved_bracket (move g)) br
    (b.moved A (move g)) (b.moved_condition A _) n (dual _) hr mn d
  let W := cut (b.grid : Set (RealLie G)) (weight A g) C r
  rw [← absolute_cut A b g hc' hr] at ax
  let k := (move g).symm e
  have a : Axis (place A g) k W := by
    have f := ax.map (move g).symm
    rw [← Submodule.map_comp] at f
    have p : (move g).symm.toLinearEquiv.toLinearMap.comp
        (move g).toLinearEquiv.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro v
      exact (move g).symm_apply_apply _
    rw [p,Submodule.map_id] at f
    exact f
  let y := halve A g e
  let R := (move g).trans (move y).symm
  have top : ∀ v ∈ W, ⁅⁅e,A.x⁆,move g v⁆ = move g v := fun v hv => ax.dil _ ⟨v,hv,rfl⟩
  have shift : ∀ v ∈ W, R v = (1/2 : ℝ) • v := fun v hv => shifting A g e v (top v hv)
  refine ⟨k,y,R,narrow_cut _ _ hc' hr,a,?_,?_,shift,?_,?_⟩
  · obtain ⟨v,hv,nv,eq⟩ := (u.2.2 y).1
    have ey : y.val = g.val * (G.ex ((0:ℝ) • e.val) *
        G.ex (-Real.log 2 • (⁅e,A.x⁆).val)) := by simp [y,halve_val]
    rw [← eq,move_transport A g e 0 y ey]
    apply hx _ _ (Set.mem_image_of_mem _ hv)
    · simpa using nv
    rintro _ ⟨w,hw,rfl⟩ nw
    rw [← move_transport A g e 0 y ey,← move_transport A g e 0 y ey,eq]
    exact (u.2.2 y).2 w hw (fun e => nw (by rw [e,map_zero]))
  · simp [R,place]
  · intro v hv
    unfold weight y
    rw [advancing A g e v (top v hv),map_smul,norm_smul,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  · intro a' v hv t'
    rw [shift k a.mem]
    exact t'.trans (halve_travel A g e ax.normed)
      (by rw [lie_smul,a.inner.1 _ hv _ a.mem,smul_zero])

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.folding
