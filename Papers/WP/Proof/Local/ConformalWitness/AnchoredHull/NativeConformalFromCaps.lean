import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalAnchoredIsoperimetry
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.FilledGreenLimit
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenMinimality

/-! The native (X.6) cap argument feeds the original (X.7) exhaustion
on the same coherent surface and with the same Green source and pole. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
open Set MeasureTheory Filter InnerProductSpace
open scoped UpperHalfPlane MatrixGroups ENNReal Topology Manifold ContDiff

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Stage1
open WP.V5.Stage1.FermiCollar
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex

open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.V5.Stage1.CyclicMetric

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (x : ℍ)

local instance : IsCancelSMul (Deck Γ) ℍ :=
  CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
local instance : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l
local instance : IsCancelSMul l.group ℍ := CoherentLift.lift_free (Deck Γ) l

local notation "Q" => WP.Geometry.HyperbolicModel.OrbitSurface l.group
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
local notation "A" => WP.Geometry.HyperbolicModel.OrbitSurface.area l.group

/-- The actual filled native quotient is conformally a disk when the
finite-side and bad-cap conclusions of X.1 and X.4 hold. The finite
Dirichlet Green family belongs to this same actual coherent quotient. -/
theorem actual_native_filled_disc_of_finite_sides_and_bad_caps
    [SimplyConnectedSpace (NativeFilledPoint Γ l)]
    (h : ℝ) (hh : 0 < h) (hNonElem : ¬ IsCyclic (Deck Γ))
    (hArea : WP.V5.Local.Representation.area Γ univ = ⊤)
    (hBad : ∀ Y : Set Q, A Y ≠ 0 →
      sSup (A '' {C ∈ nativeBadGeodesicCaps l.group h | Y ⊆ C}) < ⊤)
    (hFiniteSide : ∀ c : Classes.Primitive l.group,
      InjOn (π ∘ (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)) →
      ∃ z ∉ Classes.trace l.group c,
        A (connectedComponentIn (Classes.trace l.group c)ᶜ z) ≠ ⊤)
    (U : ℕ → Set Q) (hU : ∀ n, IsOpen (U n))
    (hConn : ∀ n, IsConnected (U n)) (hComp : ∀ n, IsCompact (closure (U n)))
    (ho : ∀ n, π x ∈ U n) (hNest : ∀ n, closure (U n) ⊆ U (n + 1))
    (hCover : ⋃ n, U n = univ) (u : ℕ → Q → ℝ) (hValue : ∀ n, u n (π x) = 0)
    (hExt : ∀ n q, q ∉ U n → u n q = 0)
    (hCont : ∀ n, ContinuousOn (u n) (closure (U n) \ {π x}))
    (hBoundary : ∀ n q, q ∈ frontier (U n) → u n q = 0)
    (hHarmonic : ∀ n (z : ℍ), π z ∈ U n \ {π x} →
      HarmonicAt (realComplexLift l.group (u n)) (z : ℂ))
    (hUnit : ∀ n, HasGreenUnitSource l.group (U n) (π x) (u n) (hHarmonic n))
    (hNorm : ∀ n, ∃ B : ℝ, ∀ᶠ q in 𝓝[≠] (π x),
      |u n q - actualGreenLogPole l.group (π x) q| ≤ B) :
    Nonempty (NativeFilledPoint Γ l ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ unitDisc) := by
  have hUMono := monotone_nat_of_le_succ (fun n => subset_closure.trans (hNest n))
  obtain ⟨hPole,hPos,hMono⟩ := actual_normalized_dirichlet_green_family_monotone l.group (π x)
    U hU hConn hComp ho hNest u hValue hExt hCont hBoundary hHarmonic hNorm
  obtain ⟨V,hV,hIso⟩ := actual_nonnelementary_anchored_isoperimetry (Deck Γ) l x h hh
    hNonElem hBad ((actual_lift_total_area Γ l).trans hArea) hFiniteSide
    U hU hConn hComp hUMono hCover ho u hMono hCont hBoundary hPole hHarmonic hPos
  have hκ : 0 < anchoredIsoperimetricCoefficient h := div_pos hh (by positivity)
  exact actual_native_filled_biholomorphic_disc_of_green_unit_sources Γ l hArea (π x)
    U hU hConn hComp ho hUMono hCover u hMono hExt hCont hBoundary hPole hHarmonic hUnit hPos
    V (anchoredIsoperimetricCoefficient h) (zero_lt_one.trans_le hV) hκ hIso

end WP.V5.Local.ConformalWitness.AnchoredHull
