import JSP1045.PrymGraphActors
import JSP1045.PrymSpanCoordinates

/-! A nonzero image on the open curve detects and removes the
residual scalar ambiguity of an arithmetic graph action. -/
noncomputable section
set_option maxHeartbeats 200000
namespace JSP1045.Prym.Graph
open Function Filter Topology Near Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open Lattice.Chart Bank Cusp
local notation "K" => ℚ_[2]
local notation "ρ" => algebraMap ℚ K
variable {T U : Hall} {g : Pass U T}

private lemma send_one {h : Hom U T} {x : U.Pt} {y : T.Pt} (e : h.pt x = y) :
    h.send e e (1 : U.Route x x) = (1 : T.Route y y) := by
  have he := h.send_dock e e rfl
  rw [U.dock_rfl,T.dock_rfl] at he
  exact he

private lemma send_near {h : Hom U T} {x : U.Pt} {y : T.Pt} (e : h.pt x = y) :
    Tendsto (h.send e e) (𝓝 (1 : U.Route x x)) (𝓝 (1 : T.Route y y)) := by
  have a := (h.continuous_send e e).tendsto (1 : U.Route x x)
  rw [send_one e] at a
  exact a

set_option maxHeartbeats 45000 in
lemma based_near (pg : g.Pointed) :
    Tendsto (Ray.based g pg) (𝓝 (1 : U.Anchor)) (𝓝 (1 : T.Anchor)) :=
  by
    let e := (g.loc_lift U.zero).symm.trans (congrArg T.loc pg)
    have eq : Ray.based g pg = g.send e e := funext fun q => rfl
    rw [eq]
    exact send_near (h := g.toHom) e

private theorem scalar_identity {n l k : Type} [Fintype n] [Fintype l] [Fintype k]
    {i : Matrix n k ℚ} {j : Matrix l k ℚ} {B : (n → ℚ) → (l → ℚ) → Prop}
    (e : ∀ v w, B v w ↔ ∃ t, i *ᵥ t = v ∧ j *ᵥ t = w)
    (inj : Injective i.mulVec) {x : n → K} {w : l → K} (nw : w ≠ 0)
    (h : (x,w) ∈ spanGraph B) (c : K) (hit : (c • x,w) ∈ spanGraph B) : c = 1 := by
  have hc : (c • x,c • w) ∈ spanGraph B := (spanGraph B).smul_mem c h
  obtain ⟨t,ht,ht'⟩ := (spanGraph.columns e _ _).mp hit
  obtain ⟨u,hu,hu'⟩ := (spanGraph.columns e _ _).mp hc
  have eq : t = u := (i.injective_mulVec_map_iff ρ).mpr inj (ht.trans hu.symm)
  have r : c • w = w := by rw [← hu',← eq,ht']
  apply smul_left_injective K nw
  change c • w = (1 : K) • w
  rw [r,one_smul]

variable [Current] {S : Hall} {b : CurveInduction S} {o : Hom T b.Y.H} {z : o.ψ b.t = 0}
    {n l k : Type} [Fintype n] [DecidableEq n] [Fintype l] [DecidableEq l] [Fintype k]
    (a : MarkedRay (H b) (basicEdge b o z) (T.loc T.zero).toRingHom)
    (V : Coeff (H b) n) (P : ArithmeticSystem 2 T l)

def ProjectiveAt (N : Matrix n n ℚ) : Prop :=
  ∀ᶠ q in 𝓝 (1 : T.Anchor), ∃ c : K,
    (V.tr _ _ (a.up a q)).val * N.map ρ = c • N.map ρ

theorem remove_scalar {i : Matrix n k ℚ} {j : Matrix l k ℚ}
    {B : (n → ℚ) → (l → ℚ) → Prop}
    (e : ∀ v w, B v w ↔ ∃ t, i *ᵥ t = v ∧ j *ᵥ t = w)
    (inj : Injective i.mulVec)
    (pg : g.Pointed) (act : Acts a V P (fun x y => (x,y) ∈ spanGraph B) g pg)
    {N : Matrix n n ℚ} (pr : ProjectiveAt a V N)
    {x : n → ℚ} {w : l → ℚ} (hx : x ∈ N.mulVecLin.range)
    (h : B x w) (nw : w ≠ 0)
    (fix : ∀ᶠ r in 𝓝 (1 : T.Anchor), (P.tr _ _ r).val *ᵥ (ρ ∘ w) = ρ ∘ w) :
    ∀ᶠ r in 𝓝 (1 : U.Anchor),
      (V.tr _ _ (a.up a (Ray.based g pg r))).val *ᵥ (ρ ∘ x) = ρ ∘ x := by
  have sub : (ρ ∘ x,ρ ∘ w) ∈ spanGraph B := Submodule.subset_span ⟨x,w,h,rfl⟩
  filter_upwards [(based_near pg).eventually pr,(based_near pg).eventually fix] with q qc qf
  obtain ⟨c,he⟩ := qc
  have mul : (V.tr _ _ (a.up a (Ray.based g pg q))).val *ᵥ (ρ ∘ x) = c • (ρ ∘ x) := by
    obtain ⟨v,rfl⟩ := hx
    rw [mulVecLin_apply,show ρ ∘ (N *ᵥ v) = N.map ρ *ᵥ (ρ ∘ v) from
      funext ((ρ).map_mulVec N v),mulVec_mulVec,he,Matrix.smul_mulVec]
  have hit := act q _ _ sub
  rw [mul,qf] at hit
  have ne : ρ ∘ w ≠ 0 := by
    intro z
    apply nw
    exact funext fun i => (ρ).injective ((congrFun z i).trans (_root_.map_zero _).symm)
  have co : c = 1 := scalar_identity e inj ne sub c hit
  rw [mul,co,one_smul]
end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.remove_scalar
