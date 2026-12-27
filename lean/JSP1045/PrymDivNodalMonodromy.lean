import JSP1045.PrymDivDiskSquare

/-! The meridian of a generic vertical time axis acts unipotently on
the anti-invariant coefficient with square-zero difference. -/
noncomputable section
set_option maxHeartbeats 220000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients
open Analytic Betti Filter _root_.Topology MumfordTate.M Milnor Matrix
open scoped unitInterval

variable {n : Type} [DecidableEq n] [Fintype n]
    {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K}
    {C : FreeBase (hallChart J) W.ι}
    {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ} {y : C.forget.An b}
    (F : WholeCover W u C) (a : SectionAt (W := W) y)
    {P : InteriorCover W u C}
    {V : Coeff C.star.U.H n} [StiffGeometry] [Smooth X.π]

open Lattice.Chart

include F in
theorem meridian_square (hd : ∀ x, X.π.rdim x = 1)
    (mv : MinusAction C.star.U.H P.curve P.flip V.toArithmeticSystem)
    (hy : Based y) {g : ℂ → C.star.U.H.Mark} {T : GL n ℂ}
    (r : Rides C.toCurveInduction (a.path hy) g)
    (m : Meridian V.toArithmeticSystem g T) : (T.val - 1)^2 = 0 := by
  obtain ⟨A,_⟩ := F.star_cart P
  have nd := F.nodal a hd
  obtain ⟨ε,⟨ss,⟨R,tr⟩⟩,x,γ,hγ,eq⟩ :=
    ((nd.square.and (nd.transport (F.exchange_chart a hd))).and
      (small_circle (b := C.toCurveInduction) (V := V)
        (p := fun w => hy.point (a.j w)) r m)).exists
  have hr (i) : (Sp.map C.star.loc.ψ).pt (C.star.U.H.seat (γ i)) =
      (a.j (spin ε i)).val := by
    refine (C.star.loc.seatOfEq (hγ i)).trans ?_
    exact Sp.pt_toRingHom _
  have hs := F.disk_square a A (V := V) γ hr mv R tr (ss R tr)
  apply square_inv
  rw [← eq]
  let f : Matrix n n ℚ →+* Matrix n n ℂ := (algebraMap ℚ ℂ).mapMatrix
  change (f (V.betti x x (.mk γ)).val - 1)^2 = 0
  rw [← map_one f,← map_sub,← map_pow,hs,map_zero]

include F in
theorem unipotent (hd : ∀ x, X.π.rdim x = 1)
    (mv : MinusAction C.star.U.H P.curve P.flip V.toArithmeticSystem)
    (hy : Based y) : Unipotent (b := C.toCurveInduction) V (a.path hy) :=
  fun _ _ r m => ⟨2,F.meridian_square a hd mv hy r m⟩

include F in
theorem model (hd : ∀ x, X.π.rdim x = 1)
    (mv : MinusAction C.star.U.H P.curve P.flip V.toArithmeticSystem)
    (prime : C.PrimeTime) (good : V.Good) : Nonempty (Lattice.Chart.Model C.toCurveInduction V) := by
  obtain ⟨b,y,a,hy,ker,p⟩ := generic_probe C prime
  exact p.model (fun x => (ker x).mp) good (F.unipotent a hd mv hy)

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.meridian_square
#print axioms JSP1045.Prym.WholeCover.model
