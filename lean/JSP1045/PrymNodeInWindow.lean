import JSP1045.PrymNodeAlignment
import JSP1045.PrymNodeScope
import JSP1045.PrymNodePencilRead

/-! Use the open window on the whole cover for the local cochain,
and the support on the compact curve for the algebraic pencil.
The two restrictions need only hold at the centre. -/
noncomputable section
set_option maxHeartbeats 310000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter _root_.Topology TopologicalSpace
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic Betti
local notation "D" => ℂ × ℂ
local notation "𝓕" => 𝓝[>] (0:ℝ)
variable {K R : Type} [Field K] [CommRing R] {P : SNC K}
    {ι : Type} [Fintype ι] {X Y : SchFT R} {φ : K →+* R}
    {q : SFT.Cart (Sp.map φ) X P.bar} {t : R} {c : ι → R} {p : Y ⟶ X}
    {y : Y.X.Raw} {m : (omega Y).Raw}
    {A H : (omega P.bar).Raw} {B : ι → (omega P.bar).Raw}
    {G : D → P.bar.X.pt ℂ} {g : D → Y.X.pt ℂ} {τ : D → ℂ}
    {β : ℂ → (Sp R).pt ℂ} {C : ι → ℂ → ℂ}
    {T V : Scheme.{0}} {Z : SFT T} {S : SFT V} {ρ : Sp R ⟶ T} {σ : Sp K ⟶ V}
    {F : D → Z.X.pt ℂ} {U : TopologicalSpace.Opens P.bar.X} {W : Set (Z.X.pt ℂ)}
    {j : SFT.Cart ρ Y Z} {a : SFT.Cart σ P.bar S} {d : Z.X ⟶ S.X} {w : (Sp K).pt ℂ}
    {δ : ∀ ε : ℝ, (cochain ℂ (Y.π.An (β ((ε:ℂ)^2)))).E 1}
    (e : Aligned j a (p.hom ≫ q.hom) d β w F τ G g)

include e in
theorem Aligned.window
    (eq : y • m = (differential p).rawMap (pencilForm (P := P) (X := X) q.over t c A H B))
    (reg : (omega Y).RegOn (p.hom ⁻¹ᵁ (q.hom ⁻¹ᵁ U)) m)
    (hx : (G 0).support ∈ U)
    (time : ∀ᶠ u in 𝓝[≠] (0:ℂ), (β u).toRingHom t = u ∧
      ∀ i, (β u).toRingHom (c i) = C i u) :
    PencilRead (P := P) q t c p y m A H B G g τ β (fun i => C i ∘ τ) := by
  have u := ((pt.continuous_support.tendsto _).comp e.central.continuousAt.tendsto).eventually
    (U.isOpen.eventually_mem hx)
  have tg := e.time.continuousAt.tendsto
  rw [e.zero] at tg
  refine ⟨eq,e.central,?_⟩
  filter_upwards [u,e.project,tg.eventually (eventually_nhdsWithin_iff.mp time)]
    with z hu hz hw nz
  obtain ⟨h,_,b,k⟩ := hz nz
  change (G z).support ∈ U at hu
  rw [← k] at hu
  rw [pt.pt_comp] at k
  exact ⟨h,b,k,(hw nz).1,(hw nz).2,reg hu⟩

include e in
theorem Aligned.scope (op : IsOpen W) (hx : F 0 ∈ W)
    (cyc : ∀ᶠ ε : ℝ in 𝓕, (cochain ℂ (Y.π.An (β ((ε:ℂ)^2)))).Cycle (δ ε) ∧
      ∀ x : Y.π.An (β ((ε:ℂ)^2)), j.hom.pt x.val ∈ W →
        LocalPrimitive Y (β ((ε:ℂ)^2)) (δ ε) m x) :
    ∀ᶠ R in 𝓕, OnDisk Y (fun ε : ℝ => β ((ε:ℂ)^2))
      (fun _ x => j.hom.pt x.val) δ m g F R τ := by
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (e.project.and (e.hol.continuousAt.eventually (op.eventually_mem hx)))
  filter_upwards [(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with R hR
  filter_upwards [cyc,self_mem_nhdsWithin] with ε hε pos
  refine ⟨hε.1,fun z hz t x eq => ?_⟩
  have n : τ z ≠ 0 := t.trans_ne (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
    (show 0 < ε from pos).ne'))
  obtain ⟨u,hw⟩ := sub (Metric.closedBall_subset_closedBall hR.le hz)
  obtain ⟨_,pr,base,_⟩ := u n
  exact ⟨j.pb.pt_ext (eq.trans pr.symm) (x.prop.trans ((congrArg β t.symm).trans base.symm)),
    hε.2 x (eq.symm ▸ hw)⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.Aligned.window
#print axioms JSP1045.Prym.Graph.Aligned.scope
