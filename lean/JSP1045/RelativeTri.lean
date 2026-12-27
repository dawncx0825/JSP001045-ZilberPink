module
public import JSP1045.RelativeSweep
import OAI.NumberTheory.Transcendence.Eff.QE

/-! Simultaneous semialgebraic triangulation of the fibers of a cube.
No topology on the parameter space is required. -/
@[expose] public noncomputable section
namespace JSP1045.PanelGrowth.RelativeTri

open Set Topology
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo Cut MvPolynomial

variable {T : Type} [SACoord T] {D B : Type}

private def coeffRing (T : Type) [SACoord T] : Subring (T → ℝ) where
  carrier := {f | SA univ f}
  zero_mem' := SA.real_zero
  one_mem' := SA.real_one
  add_mem' hf hg := SA.add hf hg
  mul_mem' hf hg := SA.mul hf hg
  neg_mem' hf := SA.neg hf

private def valAt (t : T) : coeffRing T →+* ℝ :=
  (Pi.evalRingHom _ t).comp (coeffRing T).subtype

local notation "R" => coeffRing T

private def scalar (T : Type) [SACoord T] : ℝ →+* coeffRing T :=
  (RingHom.pi (fun _ => RingHom.id ℝ)).codRestrict _ (fun _ => SA.const_univ)

private lemma signs [SA.QE] {p : T × (D → ℝ) → Prop} (hp : SA univ p) :
    ∃ s : Finset (MvPolynomial D R), ∀ u x y,
      (∀ q ∈ s, 0 < q.eval₂ (valAt u) x ↔ 0 < q.eval₂ (valAt u) y) →
      (p (u,x) ↔ p (u,y)) := by
  classical
  obtain ⟨n,c,Q,hc,hQ,eq⟩ := hp.factors
  have rep (i : Fin n) : ∃ a : MvPolynomial D R, ∀ u x, a.eval₂ (valAt u) x = c i (u,x) := by
    rcases hc i with ⟨g,hg,e⟩ | ⟨g,⟨j,d,hd,rfl⟩,e⟩
    · refine ⟨C ⟨g,SA.of_coord hg⟩,fun u x => ?_⟩
      rw [eval₂_C,e]
      rfl
    · change d = id at hd
      subst d
      exact ⟨X j,fun u x => by rw [eval₂_X,e]; rfl⟩
  choose a ha using rep
  let L := eval₂Hom (C.comp (scalar T)) a
  have check (q : MvPolynomial (Fin n) ℝ) (u : T) (x : D → ℝ) :
      (L q).eval₂ (valAt u) x = q.eval₂ (RingHom.id ℝ) (fun i => c i (u,x)) := by
    change eval₂Hom (valAt u) x (eval₂ _ _ _) = _
    rw [eval₂_comp_left]
    congr 1
    · ext r
      simp only [RingHom.comp_apply,eval₂Hom_C]
      rfl
    · exact funext fun i => ha i u x
  obtain ⟨s,hs⟩ := (hQ.qf_of_mem (e := RingHom.id ℝ) (fun r _ => ⟨r,rfl⟩)).tests
  refine ⟨s.image L,fun u x y h => (eq _).trans ((hs _ _ ?_).trans (eq _).symm)⟩
  intro q hq
  rw [← check,← check]
  exact h _ (Finset.mem_image_of_mem L hq)

theorem step [SA.QE] {n : ℕ} (ih : Every (Fin n → I)) : Every (Fin (n+1) → I) := by
  classical
  intro T _ B _ p hp
  let := Fintype.ofFinite B
  let q (i : Option B) (z : T × (Fin (n+1) → ℝ)) :=
    ∃ x, i.elim True (fun b => p b (z.1,x)) ∧ (fun j => (x j : ℝ)) = z.2
  have hq (i : Option B) : SA univ (q i) := by
    cases i <;> simp only [q,Option.elim] <;> sadef
  choose s hs using fun i => signs (hq i)
  exact by_tests ih valAt (fun r => r.prop) p (Finset.univ.biUnion s)
    (fun i u x y h => hs i u x y (fun Q hQ =>
      h Q (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hQ⟩)))

theorem cube (n : ℕ) : Every (Fin n → I) := by
  have : SA.QE := @Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep
  induction n with
  | succ n ih => exact step ih
  | zero =>
    intro T _ B _ p _
    refine ⟨Fin 0, inferInstance, Prod.snd, SA.self.snd, fun t =>
      ⟨⟨.id, SA.self, univ, ?_⟩,fun i x y _ => by rw [Subsingleton.elim x y]⟩⟩
    ext x
    exact iff_of_true ⟨x,rfl⟩ (subset_univ _)

end JSP1045.PanelGrowth.RelativeTri
#print axioms JSP1045.PanelGrowth.RelativeTri.cube
