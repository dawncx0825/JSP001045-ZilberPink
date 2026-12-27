import OAI.NumberTheory.Transcendence.Lefschetz.StiffGeometry

/-! Local motions on a doubled curve descend from motions on a single
sheet preserving the meeting locus. The omitted nodes form a union of
open and closed components of this locus. -/
noncomputable section
namespace JSP1045.Prym.Central
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti

variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]

private lemma choice_continuous {Z : Type} [TopologicalSpace Z] {a b : Set Z}
    (ca : IsClosed a) (cb : IsClosed b) (cover : ∀ z, z ∈ a ∨ z ∈ b)
    (f g : Z → Y) (z : Z) (cf : ContinuousAt f z) (cg : ContinuousAt g z)
    (eq : z ∈ a → z ∈ b → f z = g z) [∀ w, Decidable (w ∈ a)] :
    ContinuousAt (a.piecewise f g) z := by
  by_cases ha : z ∈ a
  · by_cases hb : z ∈ b
    · rw [ContinuousAt,piecewise_eq_of_mem _ _ _ ha]
      exact Tendsto.piecewise (cf.tendsto.mono_left inf_le_left)
        ((eq ha hb).symm ▸ cg.tendsto.mono_left inf_le_left)
    apply cf.congr
    filter_upwards [cb.isOpen_compl.eventually_mem hb] with w hw
    exact (piecewise_eq_of_mem _ _ _ ((cover w).resolve_right hw)).symm
  apply cg.congr
  filter_upwards [ca.isOpen_compl.eventually_mem ha] with w hw
  exact (piecewise_eq_of_notMem _ _ _ hw).symm

theorem fold_move (π : X → B) (p : Y → X) (l r : X → Y)
    (cp : Continuous p) (cl : Continuous l) (cr : Continuous r)
    (lp : LeftInverse p l) (rp : LeftInverse p r)
    (lc : IsClosed (range l)) (rc : IsClosed (range r))
    (surj : ∀ y, y ∈ range l ∨ y ∈ range r)
    {U S : Set X} (op : IsOpen U) (closed : IsClosed (U ∩ S)) (sub : Uᶜ ⊆ S)
    (eq : ∀ x, x ∈ S ↔ l x = r x)
    (y : Y) (h : CanMove π S (p y)) : CanMove (π ∘ p) (p ⁻¹' U) y := by
  classical
  obtain ⟨g,hg⟩ := CanMove.iff_exists.mp h
  let j (z : Y × B) := (p z.1,z.2)
  have cj : Continuous j := (cp.comp continuous_fst).prodMk continuous_snd
  let k := g ∘ j
  let a : Set (Y × B) := Prod.fst ⁻¹' range l
  let b : Set (Y × B) := Prod.fst ⁻¹' range r
  have ca : IsClosed a := lc.preimage continuous_fst
  have cb : IsClosed b := rc.preimage continuous_fst
  have cover (z : Y × B) : z ∈ a ∨ z ∈ b := surj z.1
  have left (z : Y × B) (hz : z ∈ a) : l (p z.1) = z.1 := by
    obtain ⟨x,hx⟩ := hz
    rw [← hx,lp x]
  have right (z : Y × B) (hz : z ∈ b) : r (p z.1) = z.1 := by
    obtain ⟨x,hx⟩ := hz
    rw [← hx,rp x]
  let f := a.piecewise (l ∘ k) (r ∘ k)
  have pf (z) : p (f z) = k z := by
    by_cases m : z ∈ a
    · rw [show f z = l (k z) from piecewise_eq_of_mem _ _ _ m,lp]
    rw [show f z = r (k z) from piecewise_eq_of_notMem _ _ _ m,rp]
  have H := (cj.tendsto (y,π (p y))).eventually hg
  have tk : Tendsto k (𝓝 (y,π (p y))) (𝓝 (p y)) := by
    have a := H.self_of_nhds
    have q : k (y,π (p y)) = p y := a.2.2.2 rfl
    have ck := (show ContinuousAt k (y,π (p y)) from a.1.comp cj.continuousAt).tendsto
    rw [q] at ck
    exact ck
  have m : ∀ᶠ z in 𝓝 (y,π (p y)), (k z ∈ S ↔ p z.1 ∈ S) → (k z ∈ U ↔ p z.1 ∈ U) := by
    by_cases hx : p y ∈ U
    · filter_upwards [tk.eventually (op.eventually_mem hx),
        ((cp.comp continuous_fst).tendsto (y,π (p y))).eventually (op.eventually_mem hx)]
        with z hz hz'
      exact fun _ => iff_of_true hz hz'
    have u : ∀ᶠ x in 𝓝 (p y), x ∈ U ↔ x ∉ S := by
      filter_upwards [closed.isOpen_compl.eventually_mem (show p y ∉ U ∩ S from fun q => hx q.1)]
        with x h
      exact ⟨fun a s => h ⟨a,s⟩,fun s => Classical.byContradiction (fun n => s (sub n))⟩
    filter_upwards [tk.eventually u, ((cp.comp continuous_fst).tendsto (y,π (p y))).eventually u]
      with z hz hz'
    exact fun v => hz.trans ((not_congr v).trans hz'.symm)
  apply CanMove.iff_exists.mpr
  refine ⟨f,?_⟩
  filter_upwards [H,m] with z hz mz
  have ck : ContinuousAt k z := hz.1.comp cj.continuousAt
  have c : ContinuousAt f z := by
    apply choice_continuous ca cb cover _ _ z (cl.continuousAt.comp ck) (cr.continuousAt.comp ck)
    intro ha hb
    exact (eq _).mp (hz.2.2.1.mpr ((eq _).mpr ((left z ha).trans (right z hb).symm)))
  refine ⟨c,show π (p (f z)) = z.2 by rw [pf]; exact hz.2.1,
    show p (f z) ∈ U ↔ p z.1 ∈ U by rw [pf]; exact mz hz.2.2.1,?_⟩
  intro hf
  have hfix : k z = p z.1 := hz.2.2.2 hf
  by_cases ha : z ∈ a
  · rw [show f z = l (k z) from piecewise_eq_of_mem _ _ _ ha,hfix,left z ha]
  rw [show f z = r (k z) from piecewise_eq_of_notMem _ _ _ ha,hfix,right z ((cover z).resolve_left ha)]

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.fold_move
