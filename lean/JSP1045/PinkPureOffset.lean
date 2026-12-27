import JSP1045.PinkPureRead

noncomputable section
namespace JSP1045.PinkBridge.CuspPlane
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Analytic Set Filter Topology
open FlagLinePower Disk

variable {m : PointedDomain} {l : m.PureDomainData} {L : FlagLine l.directStage}
    {K J : m.Level} {P : CuspPlane L K} {d : ℝ} {n : ℕ}

lemma Expansion.offset {δ : m.moves} (E : P.Expansion J δ d)
    (hd : 0 < d) {z} (hz : z ∈ Disk.core P.b) (t : P.κ → ℝ) (u : (high L n).formSpace (m.deck J)) :
    E.f n u (q P.b (z + Disk.shift P.b t)) • P.v n (scale P.b d z) =
      slash (high L n) (δ * P.d (d • t)) u.val (P.p (scale P.b d z)) := by
  have h := core_zone P.b (width_pos hd P.pos) hz
  have e := E.value _ (shift_zone P.b h t) n u
  have y := scale_zone P.b hd h
  rw [scale_shift,P.action n _ y,P.move _ y,slash,← map_smul] at e
  have a := congrArg (travel (high L n) (P.d (d • t))⁻¹) e
  dsimp only at a
  rw [← travel_mul,inv_mul_cancel,travel_one,← travel_mul] at a
  rw [slash,mul_inv_rev,mul_smul]
  exact a

open Rotation
def amount {κ : Type} [DecidableEq κ] (c : Finset κ) (a : κ → ℚ) (i : κ) : ℝ :=
  if i ∈ c then a i else 0

lemma rotate {κ : Type} [DecidableEq κ] {c b : Finset κ} (s : c ⊆ b)
    (z : κ → ℂ) (a : κ → ℚ) :
    q b (z + Disk.shift b (amount c a)) = twist c a * q b z := by
  funext i
  by_cases h : i ∈ c
  · simp [q,Disk.shift,amount,Rotation.twist,Rotation.turn,h,s h,mul_add,Complex.exp_add,mul_comm]
  simp [q,Disk.shift,amount,Rotation.twist,h]

lemma amount_rat (D : ℕ) (c : Finset P.κ) (a : P.κ → ℚ) :
    P.d ((D : ℝ) • amount c a) ∈ m.rats := by
  convert P.rational (fun i => (D : ℚ) * if i ∈ c then a i else 0) using 2
  funext i
  by_cases h : i ∈ c <;> simp [amount,h]

lemma Expansion.lower (E : P.Expansion J 1 d) (hd : 0 < d)
    (F : FormSystem (high L n) (m.deck J)) (nz : ∀ x, ∃ i, (F.f i).val x ≠ 0) :
    ∃ (k : ℕ) (T : Finset (Draw P.b F.J)) (C : ℝ), 0 < C ∧ ∀ z ∈ Disk.core P.b,
      radius P.b (q P.b z) ^ k ≤ C *
        ∑ a ∈ T, ‖Rotation.read (fun i => E.f n (F.f i)) a (q P.b z)‖ := by
  obtain ⟨k,T,C,h,w⟩ := Rotation.lower (b := P.b) (f := fun i => E.f n (F.f i))
    (isCompact_closedBall 0 1) (fun x hx i => holAt_of_analyticAt ((E.an x hx).self_of_nhds n (F.f i)))
    (fun x hx => by
      filter_upwards [surj P.b (width_pos hd P.pos) x hx] with y hy
      obtain ⟨z,hz,rfl⟩ := hy
      obtain ⟨i,e⟩ := nz (P.p (scale P.b d z))
      exact ⟨i,fun t => e (by rw [← E.read hz n (F.f i),t,zero_smul])⟩)
  exact ⟨k,T,C,h,fun z hz => w _ (q_mem P.b z hz).1⟩

end JSP1045.PinkBridge.CuspPlane
#print axioms JSP1045.PinkBridge.CuspPlane.Expansion.offset
#print axioms JSP1045.PinkBridge.CuspPlane.Expansion.lower
