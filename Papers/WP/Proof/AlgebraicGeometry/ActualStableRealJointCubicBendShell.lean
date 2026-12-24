import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendSingle
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakReferenceLimit

/-! Read the ordinary first variation on shrinking physical shells. -/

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

local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "Q₁" => K.N.metrics.curvature 0

local notation "C" => Fin (Exists.choose (finite hr))

theorem translate_limit (j : ℕ) :
    Tendsto (fun s => ∫ x, deriv (rise s) x * translateWeight j x)
      (𝓝[>] 0) (𝓝 (if j = 1 then 1 else 0)) := by
  have hv : translateWeight j 0 = if j = 1 then 1 else 0 := by
    rcases j with _|(_|j)
    · norm_num [translateWeight]
    · norm_num [translateWeight]
    · simp [translateWeight]
  rw [← hv]
  refine (average_limit (translate_continuous j)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro x hx
  have h : deriv (rise s) x ≠ 0 := left_ne_zero_of_mul hx
  exact ⟨lt_of_not_ge (fun he => h (rise_first hs he)),
    le_of_not_gt (fun he => h (rise_last hs he.le))⟩

theorem translated_limit (hp : 2 < 2 * g + n) (t : Fin n) (a : ℝ) (hd : 1 < d₀) :
    Tendsto (fun s => translatedVolume hp t a (deriv (rise s))) (𝓝[>] 0)
      (𝓝 (volumeCoeff hp t a 1)) := by
  have h := tendsto_finsetSum (Finset.range d₀)
    (fun j _ => (translate_limit j).mul_const (volumeCoeff hp t a j))
  simpa only [translatedVolume,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.mpr hd)] using h

def shellValue (s : ℝ) :=
  limUnder atTop (fun k => ∑ l, ∫ y, K.singleBend (deriv (rise s)) k l y)

theorem single_shell (hc : K.commonSweeps) (hd : 1 < d₀) :
    (∀ᶠ s in 𝓝[>] (0 : ℝ), readsMass (K.singleBend (deriv (rise s))) (K.shellValue s)) ∧
      Tendsto K.shellValue (𝓝[>] 0) (𝓝 (volumeCoeff hr t a 1)) := by
  have h : ∀ᶠ s in 𝓝[>] (0 : ℝ), readsMass (K.singleBend (deriv (rise s)))
      (translatedVolume hr t a (deriv (rise s))) := by
    have hd' : 0 < (d₀ : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hd
    have ha := K.positive
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show 0 < a / d₀ / 4 / 2 by positivity))] with s hs hu
    change 0 < s at hs
    change s < a / d₀ / 4 / 2 at hu
    refine K.single_read hc (contDiff_one_iff_deriv.mp (rise_smooth s)).2
      ⟨s,2*s,hs,by linarith,?_⟩
    intro x hx
    rcases le_or_gt x s with h|h
    · exact rise_first hs h
    exact rise_last hs (le_of_not_gt fun e => hx ⟨h,e⟩)
  refine ⟨?_, (translated_limit hr t a hd).congr' (h.mono fun s hs => hs.2.limUnder_eq.symm)⟩
  filter_upwards [h] with s hs
  rw [shellValue,hs.2.limUnder_eq]
  exact hs

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
