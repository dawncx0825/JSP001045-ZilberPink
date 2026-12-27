import JSP1045.PinkCuspDecay

noncomputable section
namespace JSP1045.PinkBridge.CuspPlane
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Analytic Set Filter Topology
open FlagLinePower Disk

variable {m : PointedDomain} {l : m.PureDomainData} {L : FlagLine l.directStage}
    {K J : m.Level} {P : CuspPlane L K} {d : ℝ} {n : ℕ}

set_option maxHeartbeats 850000 in
theorem wall_control (w : m.IntegralNeat K) (sub : J.val ≤ K.val)
    (sep : ∀ x y, (∀ g ∈ m.deck J, g • x ≠ y) → (high L n).Sep (m.deck J) x y)
    (F : FormSystem (high L n) (m.deck J)) (nz : ∀ x, ∃ i, (F.f i).val x ≠ 0)
    {D : ℕ} (hd : 0 < (D:ℝ)) (per : P.Period J 1 D)
    (i : P.κ) (hi : i ∈ P.b) (ex : P.d (Pi.single i 1) ∉ m.deck J) :
    LocalControl L J ((P.p ∘ Disk.scale P.b D) '' wall P.b i) := by
  classical
  obtain ⟨E⟩ := P.expansion hd per
  obtain ⟨k,T,C,hc,low⟩ := E.lower hd F nz
  obtain ⟨δ,r,hδ,hr,ht,e,⟨H⟩⟩ := magnify hd per k
  let α := P.d (Pi.single i 1)
  have ha : α ∈ m.deck K := (P.step i hi).1
  have rat : α ∈ m.rats := m.Gamma_rat K ha
  let tr (a : ↥T) := (D:ℝ) • amount a.val.2.1.val a.val.2.2
  let g (a : ↥T) := P.d (tr a)
  let f (a : ↥T) (z) := Rotation.read (fun j => E.f n (F.f j)) a.val (q P.b z)
  let U := Finset.univ.image g
  let S := insert δ (insert (α*δ) U)
  have sg (a : ↥T) : g a ∈ S := by exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  refine ⟨S,?_,fun N adm x => ?_⟩
  · intro j hj
    change j ∈ m.rats
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hδ
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact mul_mem rat hδ
    obtain ⟨a,-,rfl⟩ := Finset.mem_image.mp hj
    exact amount_rat D _ _
  have den := decay hd hr k ht e H i hi (n := n)
  obtain ⟨b,c,a⟩ := Control.sample (L := high L n) (Γ := m.deck J) (Γ₀ := m.deck K) (Δ := m.deck N) (U := wall P.b i)
    (p := P.p ∘ Disk.scale P.b D) (r := fun z => Rotation.radius P.b (q P.b z))
    (f := f) (n := k) (I := ↥T) (g := g) (F := fun a => F.f a.val.1)
    (v := P.v n ∘ Disk.scale P.b D) (δ := δ) (pure_summable l w)
    (fun _ h => Gamma_mono (m := m) sub h) ha ex sep
    (fun z hz => Rotation.radius_pos (q_mem P.b z hz.1.1).2)
    (by
      intro ε hε
      refine ⟨_,(compact_strip P.b ε hε).image_of_continuousOn
        (f := P.p ∘ Disk.scale P.b D) ?_,fun z hz hu => ⟨z,⟨hz.1,hu⟩,rfl⟩⟩
      exact P.cont.comp (fun z _ => (scale_an P.b D z).continuousAt.continuousWithinAt)
        (fun z hz => core_zone P.b P.pos (scale_core P.b hd hz.1.1)))
    hc (by
      intro z hz
      have h := low z hz.1.1
      rw [← Finset.sum_attach] at h
      exact h)
    (fun z hz => P.nz n _ (core_zone P.b P.pos (scale_core P.b hd hz.1.1)))
    (by
      intro z hz a
      have u := E.offset hd hz.1.1 (amount a.val.2.1.val a.val.2.2) (F.f a.val.1)
      rw [one_mul,rotate a.val.2.1.property] at u
      exact u)
    den (fun a => adm _ (sg a)) (adm δ (by simp [S])) (adm (α*δ) (by simp [S])) x
  exact ⟨n,b,c,a⟩

end JSP1045.PinkBridge.CuspPlane
#print axioms JSP1045.PinkBridge.CuspPlane.wall_control
