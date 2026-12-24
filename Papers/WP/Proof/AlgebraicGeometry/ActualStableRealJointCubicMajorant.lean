import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWeight
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleCapPole

/-! Uniform integrable control of the moment-weighted logarithmic pole on actual charts. -/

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

local notation "Sp" i:max x:max => spinEnergy K.N i (K.coreRadius i) x

theorem radial_pole (hN : GoodPotential hr₁ K.N) (l : b₀) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y ∈ K.compactCore l ∩ smoothOpen hr₁ (i₀ l),
      Controlled (Sp (i₀ l) y) D
        (realModelOneWedge (Annuli.normal (K.coreRadius (i₀ l)) y)
          (K.moment (i₀ l) y • K.chartPole (i₀ l) y)) := by
  obtain ⟨B,hB⟩ := K.core_log l
  obtain ⟨C,_,hC⟩ := K.core_rate l
  refine ⟨1 + (‖a‖ * ‖realChernCoefficient‖) ^ 2 * (B ^ 2 + C ^ 2),
    by positivity,fun y hy => ?_⟩
  have he : y ∈ (Y₀).chart (i₀ l) := ((V₀).piece l).inside hy.1.1
  have hu : K.coreRadius (i₀ l) y ≤ 1 := by
    rw [(K.core_germ he).eq_of_nhds]
    exact le_trans hy.1.2 (by norm_num)
  have ht := energy_control hy.2 (hN.1 _ _ hy.2) (K.coreRadius (i₀ l))
  refine wedge_product_bound (Q := 1) (T := Sp (i₀ l) y) ?_
    (K.weighted_pole hN ⟨he,hy.2⟩ hu (hB y hy.1) (hC y hy))
  intro u
  rw [one_mul]
  exact (ht.2.1 u).trans (le_max_left _ _)

theorem pole_majorant (hN : GoodPotential hr₁ K.N) (l : b₀) (R : ℝ) :
    ∃ f : V → ℝ, Integrable f ∧ ∀ y ∈ K.compactCore l ∩ smoothOpen hr₁ (i₀ l),
      ∀ A, Controlled (Sp (i₀ l) y) R A →
        ‖flux (Ω₁ (i₀ l) y) A (K.moment (i₀ l) y • K.chartPole (i₀ l) y)
          (Annuli.normal (K.coreRadius (i₀ l)) y)‖ ≤ f y := by
  obtain ⟨D,hD,hd⟩ := K.radial_pole hN l
  let B := max 1 (max R D)
  obtain ⟨f,hf,_,hm⟩ := K.core_spin hN l (R := B) (zero_le_one.trans (le_max_left _ _))
  refine ⟨f,hf,fun y hy A hA => ?_⟩
  have ht := energy_control hy.2 (hN.1 _ _ hy.2) (K.coreRadius (i₀ l))
  have hp (u : V) : 0 ≤ (Sp (i₀ l) y) u :=
    (sq_nonneg _).trans ((ht.1 u).trans (le_max_left _ _))
  have hQ : Controlled (Sp (i₀ l) y) 1 (Ω₁ (i₀ l) y) := by
    intro u v
    exact (ht.2.2 u v).trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_max_left _ _) (le_max_left _ _)) zero_le_one)
  rw [← localized_flux]
  exact hm y hy _ _ _ (hQ.mono hp (le_max_left _ _))
    (hA.mono hp (le_max_of_le_right (le_max_left _ _)))
    ((hd y hy).mono hp (le_max_of_le_right (le_max_right _ _)))

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
