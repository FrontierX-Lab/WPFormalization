import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicOrderScale

/-! A local angular energy and integrable mass bound without any smallness on the outer moment. -/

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

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

local notation "X₁" => BorderedWP.MarkedClass (P₁) 0
local notation "G₁" => actualWPReference g (n + 1) (stable_succ hr)
local notation "mv" => BorderedWP.move (P₁) 0 (C₁)
local notation "π₁" => forgetMarking (P₁) 0
open Physical.Holonomy Weak


open Surface.Realizable WP.V5.Local.WeilPetersson
local notation "Lw" m:max w:max => (fun y => Outside.distance (m y) (Subtype.val w))

local notation "Ω₁" i:max x:max => K.N.metrics.curvature 0 i x
local notation "B₂" j:max i:max x:max => (K.N.metrics.curvature 0 + K.correctionForm j) i x


open _root_.AlgebraicGeometry
local notation "A₀" => domains hr₁
local notation "c₁" => complexify d₀
local notation "F₀" => forget hr

local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "Y₁" i:max x:max =>
  Pieces.curve (domains hr) (Projection.onIndex F₀ i) (Projection.onChart F₀ i (c₁ x))

local notation "Vd" => Model d₀
local notation "N₁" => BorderedWP.Moduli (P₁) 0
local notation "Raw" => BorderedWP.MarkedRepresentation (P₁) 0
local notation "Y₂" i:max y:max => Pieces.curve (domains hr₁) i y
local notation "T₁" t:max => pairTurn hr₁ 0 (Fin.succ t)
open Cycles Function

local notation "Dom" i:max => LocalChart.domain (FramedChart.coordinates (source hr i))
local notation "c₂" => ContinuousLinearEquiv.symm c₁

open _root_.CategoryTheory
local notation "Qd" => source hr

variable {i j : Index (families (stable_succ hr))} {x : RealModel (WP.dimension g (n + 1))}


open Physical.Weak.Annuli
local notation "ρ₀" => Collision.Weight.squared (W₀ t) (sectionAt hr t)




set_option maxHeartbeats 1200000 in
-- At the divisor the logarithmic weight is needed. Elsewhere a constant radial weight suffices.
theorem cross_spin (hN : GoodPotential hr₁ K.N) (ε : ℝ) (hx : x ∈ (Y₀).chart i) :
    ∃ (ρ : V → ℝ) (B : ℝ), 0 ≤ B ∧
      (∀ R : ℝ, 0 ≤ R → SpinMajorant K.N i ρ x R) ∧
      ∀ᶠ y in 𝓝 x, y ∈ interior hr i → ∀ u : V,
        (K.moment i y * ‖collisionAngular hr t ε i y ![u]‖) ^ 2 ≤
          B * spinEnergy K.N i ρ y u := by
  have hx' := ((select hr).choose i).inside hx
  by_cases hz : (sectionAt hr t).coord i x = 0
  · have hh : (ρ₀) i x < 1 := by
      simp [Collision.Weight.squared,hz]
    obtain ⟨s,D,hs⟩ := K.radial_potential hx hh
    obtain ⟨B,hB,hb⟩ := K.waist_angular_energy hN ε hx hz
    refine ⟨K.coreRadius i,B,hB,fun _ hR => spin_majorant hx' hN hR hs,?_⟩
    have hc := ((W₀ t).smooth_sq (sectionAt hr t) i).continuousOn.continuousAt
      (((Y₀).chartOpen i).mem_nhds hx)
    filter_upwards [hb,hc.eventually (gt_mem_nhds hh),K.core_germ hx] with y hy hm he hi
    exact hy hi (he.trans_le hm.le)
  let ρ := squareWeight (fun _ : Model d₀ => (1 : ℂ)) (fun _ => (1 / 2 : ℝ))
  obtain ⟨s,D,hs⟩ := near_line (p := x) (f := fun _ => 1) (w := fun _ => 1 / 2)
    analyticAt_const (Eventually.of_forall fun _ => contDiffAt_const)
    (by norm_num) (by norm_num [squareWeight])
  have hs' : ∀ᶠ y in 𝓝 x, y ∈ smoothOpen hr₁ i → DominatedAt ρ y s D :=
    hs.mono fun _ hy _ => hy one_ne_zero
  let f := fun y => ‖(sectionAt hr t).coord i y‖⁻¹ * K.poleCost i ε y
  have hc := ((sectionAt hr t).smooth i).continuousOn.continuousAt
    (((Y₀).chartOpen i).mem_nhds hx)
  have hf : ContinuousAt f x :=
    (hc.norm.inv₀ (norm_ne_zero_iff.mpr hz)).mul (K.pole_cost_continuous ε i hx)
  let C := |f x| + 1
  have hC : f x < C := (le_abs_self _).trans_lt (lt_add_one _)
  refine ⟨ρ,C ^ 2,sq_nonneg _,fun _ hR => spin_majorant hx' hN hR hs',?_⟩
  filter_upwards [hf.eventually (gt_mem_nhds hC)] with y hy hi u
  have hi' : y ∈ smoothOpen hr₁ i := ⟨((select hr).choose i).inside hi.1,hi.2.2⟩
  have hn := norm_ne_zero_iff.mpr (section_nonzero hr t i hi.1 hi.2.2)
  have hm := pairMoment_bounds 0 t.succ (K.projection i y)
  have hp : ‖collisionAngular hr t ε i y ![u]‖ ≤ C * ‖u‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hy.le (norm_nonneg _))
    unfold f
    rw [mul_assoc,le_inv_mul_iff₀ (lt_of_le_of_ne' (norm_nonneg _) hn)]
    exact K.pole_cost ε i hi u
  refine (pow_le_pow_left₀ (mul_nonneg hm.1 (norm_nonneg _))
    ((mul_le_of_le_one_left (norm_nonneg _) hm.2).trans hp) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left
    (((energy_control hi' (hN.1 _ _ hi') ρ).1 u).trans (le_max_left ..)) (sq_nonneg _)

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
