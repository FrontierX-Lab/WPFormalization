import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleOneFactor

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


def capCore (_K : MeasuredCut hr t a) (δ : ℝ) (i : J₀) :=
  (Y₀).chart i ∩ ((W₀ t).squared (sectionAt hr t) i) ⁻¹' Set.Iio (δ / 4)

theorem core_open (δ : ℝ) (i : J₀) : IsOpen (K.capCore δ i) :=
  ((W₀ t).smooth_sq (sectionAt hr t) i).continuousOn.isOpen_inter_preimage
    ((Y₀).chartOpen i) isOpen_Iio

theorem core_form {δ : ℝ} (hp : 0 < δ) (hx : x ∈ K.capCore δ i) :
    (localized hr t δ).localForm i =ᶠ[𝓝 x] (E₀ t).localForm i := by
  filter_upwards [(K.core_open δ i).eventually_mem hx] with y hy
  have he : (W₀ t).scaled (sectionAt hr t) δ i y ≤ 0 := by
    have h : (W₀ t).squared (sectionAt hr t) i y < δ / 4 := hy.2
    unfold Collision.Weight.scaled
    rw [div_mul_eq_mul_div,sub_nonpos,div_le_iff₀ hp]
    linarith
  have hz : ((W₀ t).outside (sectionAt hr t) δ).weight i y = 0 :=
    Real.smoothTransition.zero_of_nonpos he
  simp only [localized,Collision.Weight.nearZero,LineTrivializationCutoff.flatten,hz,sub_zero,
    one_smul,zero_smul,add_zero]

theorem core_curvature {δ ε : ℝ} (hp : 0 < δ) (he : δ ≤ ε) (hx : x ∈ K.capCore δ i) :
    K.capCurv δ i x = K.capCurv ε i x := by
  have hy : x ∈ K.capCore ε i :=
    ⟨hx.1,lt_of_lt_of_le (show (W₀ t).squared (sectionAt hr t) i x < δ / 4 from hx.2)
      (by gcongr)⟩
  have hf := (K.core_form hp hx).trans (K.core_form (hp.trans_le he) hy).symm
  unfold capCurv
  rw [(localized hr t δ).curvature_apply _ hx.1,(localized hr t ε).curvature_apply _ hx.1]
  unfold realLineChernForm
  rw [hf.extDeriv_eq]

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
