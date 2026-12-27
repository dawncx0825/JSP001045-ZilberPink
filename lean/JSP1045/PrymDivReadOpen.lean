import JSP1045.PrymFilPotential
import JSP1045.PrymDivGluePeriod
import JSP1045.PrymFilSlow
import JSP1045.PrymLoopCenter

/-! Exact representatives on the two sheets. Relative excision is
performed before antisymmetrization, and the common zero-cochain is
adjusted so that arbitrary path increments agree without endpoint
terms. -/
noncomputable section
set_option maxHeartbeats 205000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence Betti Cell Cx

section
variable {X Y N : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace N]
    [DiscreteTopology N] {g : C(N,X)} {r l : C(X,Y)}
    {c : (cochain ℂ X).E 1}

lemma discrete_pull_zero (g : C(N,X)) (hc : (cochain ℂ X).Cycle c) :
    (pull ℂ g).f 1 c = 0 := by
  apply pathEval_ext
  intro x y p
  have h : IsLocallyConstant p := (IsLocallyConstant.iff_continuous p).mpr p.continuous
  rw [pathEval_pull,map_zero,pathEval_congr (q := Path.refl (g x)) (fun t =>
    congrArg g ((h.apply_eq_of_preconnectedSpace t 0).trans p.source)),pathEval_refl hc]

lemma half_class (cart : IsCart (pull ℂ l) (pull ℂ r) (pull ℂ g) (pull ℂ g))
    (eq : r.comp g = l.comp g) (hc : (cochain ℂ X).Cycle c) :
    ∃ (v : (cochain ℂ Y).E 1) (b d : X → ℂ), (cochain ℂ Y).Cycle v ∧
      (∀ i, b (g i) = d (g i)) ∧
      ∀ {x y : X} (p : Path x y),
        pathEval (p.map r.continuous) v = pathEval p c + (b y - b x) ∧
        pathEval (p.map l.continuous) v = d y - d x := by
  let t : (relCochain ℂ g).E 1 := fiber.mk c 0
  have ht : (relCochain ℂ g).Cycle t := by
    apply rel_cycle_one_iff.mpr
    exact ⟨hc, (discrete_pull_zero g hc).trans (map_zero _).symm⟩
  let P := relPull ℂ g l r g eq
  have sur : Surjective (P.H 1) := (cart.qiso 1).2
  obtain ⟨b,hb⟩ := sur ((relCochain ℂ g).cl t)
  obtain ⟨u,hu,rfl⟩ := Cx.cl_surj b
  rw [Cx.Hom.H_cl P hu] at hb
  obtain ⟨z,hz⟩ := ((cl_eq_cl (hu.map P) ht).mp hb).exists_d_eq (i := 0) rfl
  have hz₁ := congrArg (fun x : (relCochain ℂ g).E 1 => fiber.fst x) hz
  have hz₂ := congrArg (relCorrection g) hz
  rw [fiber.fst_d,map_sub] at hz₁
  change (cochain ℂ X).d _ (fiber.fst z) = (pull ℂ r).f 1 (fiber.fst u) - c at hz₁
  rw [relCorrection_d,map_sub] at hz₂
  change (pull ℂ g).f 0 (fiber.fst z) = (pull ℂ g).f 0 (relCorrection l u) - 0 at hz₂
  rw [sub_zero] at hz₂
  refine ⟨fiber.fst u,evalZero (fiber.fst z),evalZero (relCorrection l u),
    (rel_cycle_one_iff.mp hu).1,fun i => ?_,?_⟩
  · have k := congrArg (fun e : (cochain ℂ N).E 0 => evalZero e i) hz₂
    exact k
  intro x y p
  rw [← pathEval_pull,← pathEval_pull,(rel_cycle_one_iff.mp hu).2,pathEval_d]
  have e := congrArg (pathEval p) hz₁
  rw [map_sub,pathEval_d] at e
  exact ⟨by rw [e];abel,rfl⟩

lemma two_sheets_cochain (cart : IsCart (pull ℂ l) (pull ℂ r) (pull ℂ g) (pull ℂ g))
    (eq : r.comp g = l.comp g) (hc : (cochain ℂ X).Cycle c)
    (ext : ∀ b d : X → ℂ, (∀ i, b (g i) = d (g i)) →
      ∃ v : Y → ℂ, ∀ x, v (r x) = b x ∧ v (l x) = d x)
    (τ : C(Y,Y)) (tr : ∀ x, τ (r x) = l x) (tl : ∀ x, τ (l x) = r x) :
    ∃ a : (cochain ℂ Y).E 1, (cochain ℂ Y).Cycle a ∧
      ∀ {x y : X} (p : Path x y),
        pathEval (p.map r.continuous) a = pathEval p c ∧
        pathEval (p.map l.continuous) a = -pathEval p c := by
  obtain ⟨v,b,d,hv,agree,m⟩ := half_class cart eq hc
  obtain ⟨u,hu⟩ := ext b d agree
  let z : (cochain ℂ Y).E 0 := evalZero.symm u
  let a := v - (cochain ℂ Y).d (show (0:ℤ)+1 = 1 from rfl) z
  have ha : (cochain ℂ Y).Cycle a := hv.sub (cycle_d ..)
  refine ⟨a - (pull ℂ τ).f 1 a,ha.sub (ha.map _),?_⟩
  intro x y p
  have kr : pathEval (p.map r.continuous) a = pathEval p c := by
    unfold a
    rw [map_sub,(m p).1,pathEval_d,show evalZero z = u from AddEquiv.apply_symm_apply _ _,
      (hu y).1,(hu x).1,add_sub_cancel_right]
  have kl : pathEval (p.map l.continuous) a = 0 := by
    unfold a
    rw [map_sub,(m p).2,pathEval_d,show evalZero z = u from AddEquiv.apply_symm_apply _ _,
      (hu y).2,(hu x).2,sub_self]
  constructor
  · rw [map_sub,kr,pathEval_pull,pathEval_congr (q := p.map l.continuous)
      (fun t => tr (p t)),kl,sub_zero]
  rw [map_sub,kl,pathEval_pull,pathEval_congr (q := p.map r.continuous)
    (fun t => tl (p t)),kr,zero_sub]

end

attribute [local instance] MarkArtin.kit
  Spread.BasicFacts.assemblyStep Analytic.Connectivity.assemblyStep
  Effective.EffQE.assemblyStep Effective.DNF.assemblyStepQE Geo.SATopology.assemblyStep
  Betti.AnRegular.assemblyStep TopSite.LocalSlice.assemblyStep BettiExcision.assemblyStep

variable {T : Scheme.{0}} {X : SFT T} {L : X.X.Line} {u : X.X.Raw}
    (D : DoubleCover L (u^2)) (hu : L.Reg u) (s : T.pt ℂ)
    [DiscreteTopology ((nodes (X := X) D hu).pt s)]

lemma sheet_cocycle {c : (cochain ℂ (X.pt s)).E 1}
    (hc : (cochain ℂ (X.pt s)).Cycle c) :
    ∃ a : (cochain ℂ ((total (X := X) D hu).pt s)).E 1,
      (cochain ℂ ((total (X := X) D hu).pt s)).Cycle a ∧
      ∀ {x y : X.pt s} (p : Path x y),
        pathEval (p.map ((right D hu).an s).continuous) a = pathEval p c ∧
        pathEval (p.map ((left D hu).an s).continuous) a = -pathEval p c := by
  refine two_sheets_cochain (BettiExcision.excision s ℂ (left D hu) (right D hu) _ _
    (.inl (excision D hu)) (square D hu)) (SFT.Hom.anSquare s (aligned D hu))
    hc (extend_sheet D hu s) ((switch D hu).an s) (fun _ => rfl) ?_
  have e : left D hu ≫ switch D hu = right D hu := by
    apply SFT.Hom.ext'
    change (top D hu ≫ D.universal.deck) ≫ D.universal.deck = top D hu
    rw [Category.assoc,D.universal.deck_sq,Category.comp_id]
  exact DFunLike.congr_fun ((SFT.comp_an _ _ s).symm.trans
    (congrArg (fun f => SFT.Hom.an f s) e))

theorem sheet_cocycle_via {W : Type} [TopologicalSpace W] (b : W ≃ₜ X.pt s)
    {c : (cochain ℂ W).E 1} (hc : (cochain ℂ W).Cycle c) :
    ∃ a : (cochain ℂ ((total (X := X) D hu).pt s)).E 1,
      (cochain ℂ ((total (X := X) D hu).pt s)).Cycle a ∧
      ∀ {x y : W} (p : Path x y),
        pathEval (p.map (((right D hu).an s).comp (⟨b,b.continuous⟩ : C(W,X.pt s))).continuous) a = pathEval p c ∧
        pathEval (p.map (((left D hu).an s).comp (⟨b,b.continuous⟩ : C(W,X.pt s))).continuous) a = -pathEval p c := by
  obtain ⟨a,ha,h⟩ := sheet_cocycle D hu s (hc.map (pull ℂ (⟨b.symm,b.symm.continuous⟩ : C(X.pt s,W))))
  refine ⟨a,ha,?_⟩
  intro x y p
  have k := h (p.map b.continuous)
  rw [pathEval_pull,pathEval_congr (q := p) (fun t => b.symm_apply_apply (p t))] at k
  exact k

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.sheet_cocycle_via
end

/-! The period on an open test only involves the left window.
An oriented across-loop contributes twice on the special fibre,
and antisymmetrization contributes another factor of two. -/
noncomputable section
set_option maxHeartbeats 205000
namespace JSP1045.Prym.Near.Vary
open Function Set Filter _root_.Topology
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval
local notation "𝓕" => 𝓝[>] (0:ℝ)

variable {X B Y : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Y]
    {p : C(X,ℂ)} {d : C(X,X)} {base : X → B} {q : ℂ × I → B} {N : Set X}
    {K : LoopKit p base q d N} {U : Set X} {L : Loop p base q}
    {Z : ℝ → Type} [∀ ε, TopologicalSpace (Z ε)]
    {j : ∀ ε, Z ε → X} {c : ∀ ε, (cochain ℂ (Z ε)).E 1}
    {i : Y → X} {a : (cochain ℂ Y).E 1} {f : ℝ → ℂ} {z : ∀ ε, cohom ℂ (Z ε) 1}

lemma ChartSplit.single {g : Strip X} (h : ChartSplit K U U g) : ChartPart K U g := by
  rcases h with a|a|⟨u,v,w,hu,hv,hw,uv,vw,rfl⟩
  · exact a
  · exact a
  refine hu.join (hv.join hw vw) ?_
  filter_upwards [uv] with ε e t
  rw [splice_left,e]

lemma Reading.limit_open (read : Reading j z L f)
    (hl : L.Located K U U)
    (hc : ∀ᶠ ε in 𝓕, (cochain ℂ (Z ε)).Cycle (c ε) ∧ (cochain ℂ (Z ε)).cl (c ε) = z ε)
    (ha : (cochain ℂ Y).Cycle a) (ht : CentralTrace j c K U i a)
    {x : Y} (γ : Path x x) (e : ∀ t, i (γ t) = (L.central t).val) :
    Tendsto f 𝓕 (𝓝 (pathEval γ a)) := by
  obtain ⟨g,h,k⟩ := hl
  rw [← loopValue_cl _ ha]
  apply Reading.limit γ read k hc ha
  apply ht g h.single γ
  intro t
  exact (e t).trans ((L.fixed 1 t).symm.trans (k _ t))

lemma path_strip {x y : Y} (p : Path x x) (r : Path y y)
    (H : C(I × I,Y)) (left : ∀ t, H (0,t) = p t)
    (right : ∀ t, H (1,t) = r t) (ends : ∀ t, H (t,0) = H (t,1))
    (ha : (cochain ℂ Y).Cycle a) : pathEval p a = pathEval r a := by
  apply sub_eq_zero.mp
  refine (Module.forall_dual_apply_eq_zero_iff ℚ _).mp fun φ => ?_
  rw [map_sub,sub_eq_zero,← loopValue_cl _ ha,← loopValue_cl _ ha]
  have w := Near.loop_strip p r H left right ends
    ((Betti.post Y φ.toAddMonoidHom).H 1 ((cochain ℂ Y).cl a))
  rw [loopValue_post,loopValue_post] at w
  exact w

def AntiReading (j : ∀ ε, Z ε → X) (z : ∀ ε, cohom ℂ (Z ε) 1)
    (L : Loop p base q) (d : C(X,X)) (time : ∀ x, p (d x) = p x)
    (bt : ∀ x, base (d x) = base x) (f : ℝ → ℂ) : Prop :=
  ∃ f₁ f₂ : ℝ → ℂ, Reading j z L f₁ ∧ Reading j z (L.deckLoop d time bt) f₂ ∧
    ∀ᶠ ε in 𝓕, f ε = f₁ ε - f₂ ε

variable {time : ∀ x, p (d x) = p x} {bt : ∀ x, base (d x) = base x}
    {τ : C(Y,Y)}

lemma AntiReading.slow {V : Set X} {g : X → ℂ} {b : ∀ ε, (cochain ℂ (Z ε)).E 1}
    (read : AntiReading j z L d time bt f)
    (hl : L.Located K U V ∨ L.Located K V U)
    (step : Border j c b U V g) (hd : MapsTo d U U) (hv : MapsTo d V V)
    (hc : ∀ᶠ ε in 𝓕, (cochain ℂ (Z ε)).Cycle (c ε) ∧ (cochain ℂ (Z ε)).cl (c ε) = z ε)
    (hb : ∀ᶠ ε in 𝓕, (cochain ℂ (Z ε)).Cycle (b ε) ∧ (cochain ℂ (Z ε)).cl (b ε) = z ε)
    (left : ∀ f, ChartPart K U f → HasSlow Z j c f)
    (right : ∀ f, ChartPart K V f → HasSlow Z j b f) : Neck.Slow f := by
  obtain ⟨v,w,h,k,e⟩ := read
  refine Neck.Slow.congr (Neck.Slow.sub (f := v) (g := w) ?_ ?_) (e.mono fun _ r => r.symm)
  · exact hl.elim (fun l => step.slow hd hv l h hc hb left right)
      (fun l => step.flip.slow hv hd l h hb hc right left)
  exact hl.elim (fun l => step.slow hd hv (l.deckLoop time bt) k hc hb left right)
    (fun l => step.flip.slow hv hd (l.deckLoop time bt) k hb hc right left)

lemma AntiReading.open_limit (read : AntiReading j z L d time bt f)
    (hl : L.Located K U U)
    (hc : ∀ᶠ ε in 𝓕, (cochain ℂ (Z ε)).Cycle (c ε) ∧ (cochain ℂ (Z ε)).cl (c ε) = z ε)
    (ha : (cochain ℂ Y).Cycle a) (ht : CentralTrace j c K U i a)
    (sw : ∀ x, i (τ x) = d (i x))
    {x : Y} (γ : Path x x) (e : ∀ t, i (γ t) = (L.central t).val) :
    Tendsto f 𝓕 (𝓝 (pathEval γ a - pathEval (γ.map τ.continuous) a)) := by
  obtain ⟨u,v,r,s,h⟩ := read
  have hr := r.limit_open hl hc ha ht γ e
  have hs := s.limit_open (hl.deckLoop time bt) hc ha ht (γ.map τ.continuous)
    (fun t => (sw _).trans (congrArg d (e t)))
  exact (hr.sub hs).congr' (h.mono fun _ r => r.symm)

lemma AntiReading.ring_limit (read : AntiReading j z L d time bt f)
    (hl : L.Located K U U)
    (hc : ∀ᶠ ε in 𝓕, (cochain ℂ (Z ε)).Cycle (c ε) ∧ (cochain ℂ (Z ε)).cl (c ε) = z ε)
    (ha : (cochain ℂ Y).Cycle a) (ht : CentralTrace j c K U i a)
    (sw : ∀ x, i (τ x) = d (i x))
    (x : Y) (e : ∀ t, i x = (L.central t).val) :
    Tendsto f 𝓕 (𝓝 0) := by
  have h := read.open_limit hl hc ha ht sw (Path.refl x) e
  rw [pathEval_refl ha,pathEval_congr (p := (Path.refl x).map τ.continuous) (q := Path.refl (τ x)) (fun _ => rfl),
    pathEval_refl ha,sub_self] at h
  exact h

lemma AntiReading.trace_limit (read : AntiReading j z L d time bt f)
    (hl : L.Located K U U)
    (hc : ∀ᶠ ε in 𝓕, (cochain ℂ (Z ε)).Cycle (c ε) ∧ (cochain ℂ (Z ε)).cl (c ε) = z ε)
    (ha : (cochain ℂ Y).Cycle a) (ht : CentralTrace j c K U i a)
    (sw : ∀ x, i (τ x) = d (i x))
    {x : Y} (γ : Path x x)
    (tr : ∃ g : C(I × I,Y), (∀ t, i (g (0,t)) = (L.central t).val) ∧
      (∀ t, g (1,t) = γ t) ∧ ∀ t, g (t,0) = g (t,1)) :
    Tendsto f 𝓕 (𝓝 (pathEval γ a - pathEval (γ.map τ.continuous) a)) := by
  obtain ⟨g,l,r,b⟩ := tr
  let δ : Path (g (0,0)) (g (0,0)) :=
    ⟨⟨fun t => g (0,t),by fun_prop⟩,rfl,(b 0).symm⟩
  have h := read.open_limit hl hc ha ht sw δ l
  have e := path_strip (δ.map τ.continuous) (γ.map τ.continuous) (τ.comp g)
    (fun _ => rfl) (fun t => congrArg τ (r t)) (fun t => congrArg τ (b t)) ha
  rw [path_strip δ γ g (fun _ => rfl) r b ha,e] at h
  exact h

end JSP1045.Prym.Near.Vary

namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Betti
variable {T : Scheme.{0}} {X : SFT T} {L : X.X.Line} {a : X.X.Raw}
    (D : DoubleCover L (a^2)) (ha : L.Reg a) (s : T.pt ℂ)
    {x y : (nodes (X := X) D ha).pt s}
set_option quotPrecheck false
local notation "R" => (right (X := X) D ha).an s
local notation "L₀" => (left (X := X) D ha).an s
local notation "τ" => (switch (X := X) D ha).an s

lemma sheet_across {c : (cochain ℂ ((total (X := X) D ha).pt s)).E 1}
    (hc : (cochain ℂ ((total (X := X) D ha).pt s)).Cycle c)
    (p : Path ((glue D ha).an s x) ((glue D ha).an s y))
    {v : ℂ} (read : pathEval (p.map (R).continuous) c = v ∧
      pathEval (p.map (L₀).continuous) c = -v) :
    pathEval (across D ha s p) c -
      pathEval ((across D ha s p).map (τ).continuous) c = 2 * (2 * v) := by
  have td : left D ha ≫ switch D ha = right D ha := by
    apply SFT.Hom.ext'
    change (top D ha ≫ D.universal.deck) ≫ D.universal.deck = top D ha
    rw [Category.assoc,D.universal.deck_sq,Category.comp_id]
  have tl : (τ).comp (L₀) = R := (SFT.comp_an _ _ s).symm.trans
    (congrArg (fun f => SFT.Hom.an f s) td)
  have out : pathEval (outPath D ha s p) c = v :=
    (DFunLike.congr_fun (pathEval_congr (A := ℂ) (p := outPath D ha s p)
      (q := p.map (R).continuous) (fun _ => rfl)) c).trans read.1
  have flip : pathEval ((outPath D ha s p).map (τ).continuous) c = -v :=
    (DFunLike.congr_fun (pathEval_congr (A := ℂ) (p := (outPath D ha s p).map (τ).continuous)
      (q := p.map (L₀).continuous) (fun _ => rfl)) c).trans read.2
  have inv : pathEval ((p.map (L₀).continuous).map (τ).continuous) c = v :=
    (DFunLike.congr_fun (pathEval_congr (A := ℂ) (p := (p.map (L₀).continuous).map (τ).continuous)
      (q := p.map (R).continuous) (fun t => DFunLike.congr_fun tl (p t))) c).trans read.1
  rw [← pathEval_pull,across,pathEval_trans hc,pathEval_symm hc,out,read.2,
    pathEval_trans (hc.map _),pathEval_symm (hc.map _),pathEval_pull,pathEval_pull,flip,inv]
  ring

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Near.Vary.AntiReading.trace_limit
#print axioms JSP1045.Prym.Central.sheet_across
end


