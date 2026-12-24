import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleSamples
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngularSummation

/-! Compare the angular term of the level integral on the whole physical annulus. -/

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


def oneFactor (ε δ : ℝ) (l : b₀) (y : V) :=
  ((V₀).normalized S₀ l).realWeight y *
    localizedMass (Ω₁ (i₀ l) y) (K.capCurv ε (i₀ l) y) (K.capCurv δ (i₀ l) y)

theorem one_factor_eq (ε δ : ℝ) (l : b₀) (y : V) :
    K.oneFactor ε δ l y =
      ∑ u : Fin (d₀ + 1), ∑ v : Fin (d₀ + 1),
        radialWeight u v * K.doubleSample ε δ (node u) (node v) l y := by
  simp only [oneFactor,localizedMass,Finset.mul_sum,doubleSample]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [mul_left_comm]

theorem one_factor_sum (ε δ : ℝ) :
    (∀ l, Integrable (K.oneFactor ε δ l)) ∧
    (∑ l, ∫ y, K.oneFactor ε δ l y) =
      ∑ u : Fin (d₀ + 1), ∑ v : Fin (d₀ + 1),
        radialWeight u v * capVolume hr t 0 ((node u + node v) * a) := by
  have h := double_average (radialWeight (d := d₀))
    (fun u v => K.doubleSample ε δ (node u) (node v))
    (fun u v => (K.sample_cap ε δ (node u) (node v)).1)
  have hw : ∀ u v : ℝ, (∑ l, ∫ y, K.doubleSample ε δ u v l y) =
      capVolume hr t 0 ((u + v) * a) := fun u v => (K.sample_cap ε δ u v).2
  have he (l : b₀) : K.oneFactor ε δ l = fun y =>
      ∑ u : Fin (d₀ + 1), ∑ v : Fin (d₀ + 1),
        radialWeight u v * K.doubleSample ε δ (node u) (node v) l y :=
    funext (K.one_factor_eq ε δ l)
  simp_rw [he]
  simpa only [hw] using h

theorem one_factor_mass (ε δ : ℝ) :
    (∑ l, ∫ y, K.oneFactor ε δ l y) = capVolume hr t 0 a - capVolume hr t 0 0 := by
  rw [(K.one_factor_sum ε δ).2, ← (K.one_factor_sum ε ε).2]
  have he (l : b₀) (y : V) :
      K.oneFactor ε ε l y = K.doubleSample ε ε 1 0 l y - K.doubleSample ε ε 0 0 l y := by
    simp only [oneFactor,radial_endpoint,doubleSample,one_smul,zero_smul,add_zero,mul_sub]
  have ht := K.sample_cap ε ε 1 0
  have hu := K.sample_cap ε ε 0 0
  simp_rw [he,show ∀ l, (∫ y, K.doubleSample ε ε 1 0 l y - K.doubleSample ε ε 0 0 l y) =
    (∫ y, K.doubleSample ε ε 1 0 l y) - ∫ y, K.doubleSample ε ε 0 0 l y from
      fun l => integral_sub (ht.1 l) (hu.1 l)]
  rw [Finset.sum_sub_distrib,ht.2,hu.2]
  simp

theorem one_factor_off (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) (l : b₀) (y : V)
    (hy : y ∈ (Y₀).chart (i₀ l))
    (hd : δ / 2 < (W₀ t).squared (sectionAt hr t) (i₀ l) y) :
    K.oneFactor ε δ l y = 0 := by
  have hz : (localized hr t δ).curvature.val (i₀ l) y = 0 :=
    Classical.byContradiction fun h => hd.not_ge (supported hr t hδ hy h)
  simp only [oneFactor,capCurv,hz,smul_zero,neg_zero,Weak.radial_zero,mul_zero]

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
