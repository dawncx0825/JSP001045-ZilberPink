import JSP1045.PrymVanTotal

/-! Away from the poles the total space of the pencil is locally a
product. In these coordinates the time is a function of the base plus
the square of a normalized root coordinate. -/
noncomputable section
namespace JSP1045.Prym.Vanishing.Equation
open OAI.NumberTheory.Transcendence Analytic Betti MumfordTate.M
open Set Function Filter Topology

variable {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y] {q : C(Y,M)} (E : Equation q)

def clock (x : M) := -E.A x / E.B x

def normalize (c w : M → ℂ) (z : Y) := c (q z) * E.u z / w (q z)

lemma normalize_sq {c w : M → ℂ} {z : Y} (h : w (q z) ^ 2 = c (q z)^2 * E.B (q z))
    (hc : c (q z) ≠ 0) (hb : E.B (q z) ≠ 0) :
    E.t z = E.clock (q z) + E.normalize c w z ^ 2 := by
  rw [normalize,div_pow,h,mul_pow,mul_div_mul_left _ _ (pow_ne_zero 2 hc),E.eq,clock]
  field_simp
  ring

lemma normal_coordinates (fr : E.Frames) (y : Y) (n : E.B (q y) ≠ 0) :
    ∃ r : OpenPartialHomeomorph Y (M × ℂ), y ∈ r.source ∧
      ∀ z ∈ r.source, (r z).1 = q z ∧ E.t z = E.clock (q z) + (r z).2 ^ 2 ∧
        (E.u z = 0 → (r z).2 = 0) := by
  have : Nonempty Y := ⟨y⟩
  obtain ⟨c,hc,l⟩ := fr (q y)
  obtain ⟨w,hw⟩ := root_near (l.mono fun _ h => h.2.1) (mul_ne_zero (pow_ne_zero 2 (hc _)) n)
  have nb : ∀ᶠ z in 𝓝 (q y), E.B z ≠ 0 :=
    (l.self_of_nhds.2.1.eventually_ne (mul_ne_zero (pow_ne_zero 2 (hc _)) n)).mono
      (fun z hz => right_ne_zero_of_mul hz)
  obtain ⟨W,sub,o,m⟩ := mem_nhds_iff.mp ((l.and hw).and nb)
  have wn (z) (hz : z ∈ W) : w z ≠ 0 := by
    have t : w z ^ 2 ≠ 0 := (sub hz).1.2.2.symm ▸
      mul_ne_zero (pow_ne_zero 2 (hc _)) (sub hz).2
    exact fun e => t (by rw [e];norm_num)
  let g : Y → M × ℂ := fun z => (q z,E.normalize c w z)
  have eq (z) (hz : q z ∈ W) := E.normalize_sq (sub hz).1.2.2 (hc _) (sub hz).2
    (z := z)
  have cg : ContinuousOn g (q ⁻¹' W) := by
    intro z hz
    exact (q.continuous.continuousAt.prodMk
      (((sub hz).1.1.2.2 z rfl).div ((sub hz).1.2.1.comp q.continuous.continuousAt)
        (wn _ hz))).continuousWithinAt
  have bi : BijOn g (q ⁻¹' W) (Prod.fst ⁻¹' W) := by
    refine ⟨fun _ h => h,?_,?_⟩
    · intro x hx z hz e
      obtain ⟨a,b⟩ := Prod.mk.inj e
      refine E.ext _ _ a ?_ ?_
      · rw [eq x hx,eq z hz,a,b]
      · unfold normalize at b
        rw [a] at b
        exact mul_left_cancel₀ (hc _) ((div_left_inj' (wn _ hz)).mp b)
    · rintro ⟨x,r⟩ (hx : x ∈ W)
      obtain ⟨z,hz,t,u⟩ := E.full x (E.clock x+r^2) (r*w x/c x) (by
        rw [div_pow,mul_pow,(sub hx).1.2.2,clock]
        have cc := hc x
        have bb := (sub hx).2
        field_simp;ring)
      refine ⟨z,show q z ∈ W by rwa [hz],Prod.ext hz ?_⟩
      change E.normalize c w z = r
      rw [normalize,hz,u,mul_div_cancel₀ _ (hc _),mul_div_cancel_right₀ _ (wn _ hx)]
  let r := bi.toPartialEquiv g (q ⁻¹' W) (Prod.fst ⁻¹' W)
  have cr : ContinuousOn r.symm r.target := by
    intro x hx
    have h (a : M × ℂ) (ha : a ∈ r.target) :
        q (r.symm a) = a.1 ∧ E.t (r.symm a) = E.clock a.1 + a.2 ^ 2 ∧
          c (q (r.symm a)) * E.u (r.symm a) = a.2 * w a.1 := by
      have k : g (r.symm a) = a := r.right_inv ha
      have k1 : q (r.symm a) = a.1 := congrArg Prod.fst k
      have k2 : E.normalize c w (r.symm a) = a.2 := congrArg Prod.snd k
      refine ⟨k1,by rw [eq _ (r.map_target ha),k1,k2],?_⟩
      unfold normalize at k2
      rw [k1] at k2 ⊢
      exact (div_eq_iff (wn _ ha)).mp k2
    have ev : ∀ᶠ a in 𝓝 x, a ∈ r.target := (o.preimage continuous_fst).mem_nhds hx
    have cc : ContinuousAt E.clock x.1 := by
      have l' := (sub (show x.1 ∈ W from hx)).1.1
      refine ((l'.1.neg.div l'.2.1
        (mul_ne_zero (pow_ne_zero 2 (hc _)) (sub hx).2))).congr_of_eventuallyEq ?_
      refine Eventually.of_forall fun z => ?_
      dsimp [clock]
      rw [← mul_neg,mul_div_mul_left _ _ (pow_ne_zero 2 (hc z))]
    apply ContinuousAt.continuousWithinAt
    refine lift_continuousAt E.proper ?_ (u := fun b => c (q b) * E.u b) ?_ ?_ ?_
    · exact (continuousAt_fst.prodMk ((cc.comp continuousAt_fst).add
        (continuousAt_snd.pow 2))).congr_of_eventuallyEq
        (ev.mono fun a ha => Prod.ext (h a ha).1 (h a ha).2.1)
    · intro z hz hu
      obtain ⟨a,b⟩ := Prod.mk.inj hz
      rw [a] at hu
      exact E.ext _ _ a b (mul_left_cancel₀ (hc _) hu)
    · exact fun z hz => (sub hx).1.1.2.2 z ((Prod.mk.inj hz).1.trans (h x hx).1)
    · exact (continuousAt_snd.mul ((sub hx).1.2.1.comp continuousAt_fst)).congr_of_eventuallyEq
        (ev.mono fun a ha => (h a ha).2.2)
  let R : OpenPartialHomeomorph Y (M × ℂ) := {
    toPartialEquiv := r
    open_source := o.preimage q.continuous
    open_target := o.preimage continuous_fst
    continuousOn_toFun := cg
    continuousOn_invFun := cr
  }
  refine ⟨R,m,fun z hz => ⟨rfl,eq _ hz,?_⟩⟩
  intro e
  change E.normalize c w z = 0
  rw [normalize,e,mul_zero,zero_div]

end JSP1045.Prym.Vanishing.Equation
#print axioms JSP1045.Prym.Vanishing.Equation.normal_coordinates
