import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicDamped
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCut
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutMeasuredEnergy
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeCriterion

/-! Select an actual transverse cut and feed the two remaining estimates to genus three. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "T₀" => markedProjection hr
local notation "C₀" => sourceConnections hr
local notation "S₀" => arrows hr
local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "Y₀" => realDiagram S₀
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

local notation "IC" => OpenSmoothChartArrows.integrateEven Y₀ (WP.dimension g (n + 1))
  (FiniteCover.pair S₀ V₀)

open Physical OpenSmoothChartArrows MeasureTheory WP.External

local notation "d₀" => WP.dimension g (n + 1)
local notation "W₀" => exceptionWeight U₀ V₀ T₀

local notation "hr₁" => stable_succ hr

local notation "J₀" => Index (families hr₁)
local notation "R₁" => comparisons hr₁
local notation "Z₁" => realDiagram R₁
local notation "B₁" => Cutoffs.detConnection (FiniteCover.cutoffs (fullCover hr)) (R₁) (frames hr₁)
local notation "V" => RealModel d₀

open Filter
open scoped _root_.Topology ContDiff
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource WP.V5.GenuineChildCut
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.SmoothCurves
open BorderedWP Origin Physical.Surgery Filter
open scoped _root_.Topology

local notation "P₁" => actualWPPeripheral g (n + 1) (stable_succ hr)
local notation "M₁" => actualGeometricMarkingGroup (P₁)
local notation "C₁" => actualBorderedInversePrecompositionAction (P₁) 0 (M₁)
local notation "D₁" => actualWPPants g (n + 1) (stable_succ hr)
local notation "F₁" => actualWPStableFN g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)
local notation "ν₁" => actualWPStableMeasure g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)

open Physical.Boundary

open WP.V5.Local.WeilPetersson Leading Leading.Fixed Leading.Fixed.Trinion
open WP.Analysis.DifferentialPolynomials Sparse.Cubic

local notation "H₃" => (by decide : 2 < 2 * 3 + 1)

set_option maxHeartbeats 1600000 in
-- Keep the orbit, collar and comparison measure on the same two-cusp family.
theorem genus_three_cut :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 / 2 ∧ R ≤ ShortExit.bound ∧
      ∃ K : MeasuredCut (g := 3) (n := 1) H₃ 0 (R ^ 2 / 2),
        ActualReflection (stable_succ (n := 1) (g := 3) H₃) K.J ∧
        K.atlas.Transverse (stable_succ (n := 1) (g := 3) H₃) ∧
        GoodPotential (stable_succ (n := 1) (g := 3) H₃) K.N ∧
        ∃ S, K.FullBand S ∧
          ∀ (k : ℕ) (ε : ℝ), 0 < ε →
            (∀ l, K.bendControl S k l) →
            (∀ l, ∃ f, Integrable f ∧ K.coversLayers l (K.undamped S k ε l) f) → FourFour := by
  let R := min (min (1 / 2 : ℝ) ShortExit.bound) (turnRadius / 2)
  have hr' : 0 < R := lt_min (lt_min (by norm_num) ShortExit.bound_pos) (half_pos turnRadius_pos)
  have h₁ : R ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : R ≤ ShortExit.bound := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : R ≤ turnRadius / 2 := min_le_right _ _
  have he : R ^ 2 / 2 ≤ (turnRadius / 2) ^ 2 / 2 := by gcongr
  obtain ⟨K,hK,hT,hN⟩ := measured_energy (g := 3) (n := 1) H₃ (by decide) 0
    (show 0 < R ^ 2 / 2 by positivity) he
  obtain ⟨S,hS⟩ := K.full_band hK
  refine ⟨R,hr',h₁,h₂,K,hK,hT,hN,S,hS,?_⟩
  intro k ε hp hb hh
  exact (cut_iff_pivot hr' h₁ h₂).mp (K.cap_of_undamped S k hK hT hS hp hN hb hh)

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
