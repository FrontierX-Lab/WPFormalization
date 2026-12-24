import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticFibreSchur
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticFibreMetric
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticSixShuffle

/-! The actual Chern wedge on canonical hyperbolic approximations, locally on each fibre disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop.Genus

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real

open WP.Geometry.Prestable Physical.Boundary Surface Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric
variable {hr}
local notation "h₄" => hr
local notation "h₅" => stable_succ h₄
local notation "N₄" => (markedMetric h₄)
local notation "U₄" => uniformizes h₄
local notation "d₄" => WP.dimension g n
local notation "d₅" => WP.dimension g (n + 1)
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families hr)}
    {x y : Model (WP.dimension g n)}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains hr i).coordinates.domain)
    [Smooth ((domains hr).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget hr) ((domains hr).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (j := i) (x := x) (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H" => Patch.familyPoint (j := i) (x := x) (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "G" p:max => Pieces.curve (domains h₅) (Patch.i (D)) ((L) p)

section
local notation "K" => prodJ (Hermitian.J d₄)

local notation "J₄" => Hermitian.J d₄
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "Z₄" => (A₄, B₄)
local notation "φ₄" => leafLog N₄ hx S k
local notation "w₄" => leafWeight N₄ hx S k


open Puncture

open Sparse.Quintic

set_option maxHeartbeats 1500000 in
-- All fifteen terms have their two smaller factors evaluated on the ordered slots.
theorem cube_wedge {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : E [⋀^Fin 2]→L[ℝ] ℝ) (u v w t a b : E) :
    actualRealContinuousWedge 4 2 (actualRealContinuousWedge 2 2 α α) α ![u,v,w,t,a,b] =
      6 * pfSix (fun r s => α ![r,s]) u v w t a b := by
  rw [Six.wedge]
  simp only [Four.wedge,pfSix,pfFour]
  ring

local notation "S₀" => arrows hr
local notation "K₀" => ContinuousLinearEquiv.symm (complexify d₅)
local notation "p₀" => (x,z)
local notation "D₆" => ContinuousLinearMap.comp
  (ContinuousLinearEquiv.toContinuousLinearMap K₀) (fderiv ℝ (L) p₀)
local notation "x₀" => (K₀) ((L) p₀)

def sheetCube (y : ℂ) (μ : SourceMetric hr) : B [⋀^Fin 6]→L[ℝ] ℝ :=
  ((curvatureCube S₀ (Pieces.chern S₀ 0 μ)).val.val (D).i ((K₀) ((L) (x,y))))
    |>.compContinuousLinearMap ((K₀).toContinuousLinearMap.comp (fderiv ℝ (L) (x,y)))

private theorem cube_eval {r m e : ℕ} {ι : Type} {Z : ι → Family r m}
    {P : Pieces Z e} (R : P.Pairs) {M : OpenComplexLineFrames (realDiagram R)}
    (c : OpenComplexLineConnection (realDiagram R) M)
    (j : Index Z) (q : RealModel e) :
    (curvatureCube R c).val.val j q =
      actualRealContinuousWedge 4 2
        (actualRealContinuousWedge 2 2 (c.curvature.val j q) (c.curvature.val j q))
        (c.curvature.val j q) := rfl

set_option maxRecDepth 8192 in
-- Instantiate the iterated wedge at a vector of length six.
private theorem cube_pullback {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r m e : ℕ} {ι : Type} {Z : ι → Family r m}
    {P : Pieces Z e} (R : P.Pairs) {M : OpenComplexLineFrames (realDiagram R)}
    (c : OpenComplexLineConnection (realDiagram R) M)
    (j : Index Z) (q : RealModel e) (T : E →L[ℝ] RealModel e)
    (u v w t a b : E) :
    (((curvatureCube R c).val.val j q).compContinuousLinearMap T) ![u,v,w,t,a,b] =
      6 * pfSix (fun r s => c.curvature.val j q ![T r,T s]) u v w t a b := by
  rw [cube_eval,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [show T ∘ ![u,v,w,t,a,b] = ![T u,T v,T w,T t,T a,T b] by funext l; fin_cases l <;> rfl]
  rw [cube_wedge]
  rfl

set_option maxRecDepth 8192 in
-- Unfold the local pullback into the six argument slots.
private theorem read_cube (μ : SourceMetric hr) (u v w t a b : B) :
    sheetCube hx S k z μ ![u,v,w,t,a,b] =
      6 * pfSix (fun r s => (Pieces.chern S₀ 0 μ).curvature.val (D).i x₀ ![(D₆) r,(D₆) s])
        u v w t a b := by
  unfold sheetCube
  exact cube_pullback S₀ (Pieces.chern S₀ 0 μ) (D).i x₀ D₆ u v w t a b

local notation "W₆" => (fun u v : B => hessian K w₄ u v (x,z))
local notation "R₆" => (fun u v : Model d₄ => residual J₄ φ₄ u v (x,z))

set_option maxHeartbeats 1500000 in
-- Read the actual curvature via the same chart germ as the interior metric.
theorem cube_of_germ (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t)
    (μ : SourceMetric hr) (hj : μ.normSq (D).i =ᶠ[𝓝 ((L) p₀)] (N₄).normSq (D).i) :
    ∀ u v w t : Model d₄,
      π ^ 3 * sheetCube hx S k z μ
        ![hor u,hor v,hor w,hor t,A₄,B₄] =
          6 * (Real.exp (φ₄ (x,z)) * pfFour R₆ u v w t) := by
  obtain ⟨hl,hv,_⟩ := fibre_sheet hx S k hz ho
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)
  have hc := ((D).sheet_near R₄ hx D₄ (atlas h₄) (atlas h₅) hd).2.self_of_nhds.1
  have hy : x₀ ∈ (realDiagram S₀).chart (D).i := by
    change complexify d₅ x₀ ∈ (source hr (D).i).coordinates.domain
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hc
  have hs := (leaf_weight_smooth N₄ hx S k hl hv).self_of_nhds
  have hw : w₄ =ᶠ[𝓝 p₀] logMetric μ (D).i ∘ (L) := by
    filter_upwards [hl.continuousAt.eventually hj] with q hq
    exact congrArg Real.log hq.symm
  have he (r s : B) :
      (Pieces.chern S₀ 0 μ).curvature.val (D).i x₀ ![(D₆) r,(D₆) s] = (W₆) r s := by
    rw [eval_chern μ hy]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    exact (read_as_hessian μ hl hc hs hw r s).symm
  intro u v w t
  rw [read_cube,← fibre_cubic hx S k hz ho]
  have hw' := funext fun r => funext (he r)
  rw [hw',mul_left_comm]

theorem hyperbolic_cube (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) :
    ∀ᶠ j in atTop, ∀ u v w t : Model d₄,
      π ^ 3 * sheetCube hx S k z (approximation N₄ j)
        ![hor u,hor v,hor w,hor t,A₄,B₄] =
          6 * (Real.exp (φ₄ (x,z)) * pfFour R₆ u v w t) := by
  have hv := (fibre_sheet hx S k hz ho).2.1
  filter_upwards [approximation_agrees N₄ (D).i hv] with j hj
  exact cube_of_germ hx S k hz ho (approximation N₄ j) hj

end
end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
