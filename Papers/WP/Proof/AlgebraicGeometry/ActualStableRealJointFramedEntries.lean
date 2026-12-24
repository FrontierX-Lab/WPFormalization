import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFreshCompatibility
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNearbyCurvature
/-! The curvature coming from local logarithmic frames gives the physical sheet entries. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} {hr : 2 < 2 * g + n}


open Forget Pieces Forget.Descent
open Collision (stable_succ dimension_succ markedLine)
open Collision.FibrePatch
namespace Drop

local notation "hr₁" => stable_succ hr

attribute [local instance] finiteType
local notation "R₀" => comparisons hr
local notation "S₀" => arrows hr
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

open MeasureTheory
local notation "T₀" => markedProjection hr
local notation "D₀" => dimension_succ hr
local notation "C₀" => sourceConnections hr
local notation "Z₀" => logarithmicConnection hr


local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "W₀" => exceptionWeight U₀ V₀ T₀





local notation "q" => complexify (WP.dimension g (n + 1))


variable (i : Fin (Drop.finite hr).choose) {j : Fin (finite_base hr).choose}
local notation "Src" => FiniteCover.normalized S₀ V₀ i
local notation "Dst" => FiniteCover.normalized R₀ U₀ j
local notation "F₀" => MarkedMap.map (markedProjection hr)


local notation "A" => sheets hr i j

variable {x : RealModel (WP.dimension g n)}


local notation "B₀" =>
  Pieces.curve (domains hr) (Cutoff.target Dst) (complexify (WP.dimension g n) x)
local notation "G₀" => forget hr
local notation "I₀" => Cutoff.target Src

variable (l : (sheets hr i j).Item) {w z : RealModel 1}


open Metric


variable (S : Forget.Fibre.System (forget hr) (targetCurve hr j x)) (k : Fin S.size)

local notation "K₀" => Forget.Fibre.System.disk S k
local notation "P₀" => Forget.Fibre.System.charts S S₀
variable [Smooth (targetCurve hr j x).prestable.projection]


variable (v : RealModel 1)
variable (B : Forget.Fibre.Lift hr (targetCurve hr j x))
local notation "R₁" => refineSlice hr i j x l S k


namespace Mixed

variable (β : (realDiagram (arrows hr)).forms 4) (a b : Fin (2 * WP.dimension g n))

local notation "f₀" => sheet (regular hr) D₀ U₀ V₀ β i j x a b l


open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative

variable {f : Model (WP.dimension g n) → ℝ} {p : Model (WP.dimension g n)}
    (Y : Symbol f p) (e : Fin S.size ≃ Y.Index) (α : (realDiagram (arrows hr)).forms 2)
local notation "dd" => WP.dimension g n
local notation "ee" => WP.dimension g (n + 1)
local notation "ε" => Pi.basisFun ℝ (Fin 2)

variable (hx : complexify (WP.dimension g n) x ∈
  (domains hr ((baseCover hr).normalized (comparisons hr) j).target).coordinates.domain)

local notation "p₀" => complexify dd x
local notation "α₀" => OpenComplexLineConnection.curvature (sourceConnections hr 0)


variable {A₁ : Curvature (movingCover S hx)}

local notation "Φ" => Forget.Fibre.System.Framed S R₀ hx D₀ (atlas hr) (atlas hr₁)
  (freshMetric hr) A₁

theorem framed_read (hA : Φ) (r : Fin S.size) (z : ℂ)
    (hz : z ∈ closedBall (0 : ℂ) (S.disk r).r) :
    (freshCurvature S hx).form r (p₀, z) = A₁.form r (p₀, z) := by
  apply ContinuousAlternatingMap.ext
  intro v
  have h : v = ![v 0,v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  exact (fresh_eq S hx r hz _ _).trans (hA.reading _ _ _ _ _ _ _ r z hz _ _).symm

theorem framed_compatible (hA : Φ) (hw : ∀ r z, S.weight r r z = pointWeight Y (e r) z)
    (hc : ∀ r z, A₁.form r (p₀, z) = localForm Y (e r) z)
    (r s : Fin (2 * dd)) :
    compatible S ((realDiagram S₀).wedge α₀ α₀) r s Y
      (along R₀ (Dst).target x r) (along R₀ (Dst).target x s) e := by
  refine ⟨hw,?_⟩
  intro i l k m w T ht
  obtain ⟨R,L,hu,hv,hd,he⟩ := choose_frame hr i j x l hx S k m ht
  have ha := ((T.valid m).2 w ht).2.2.1
  have hz := ((T.valid m).2 w ht).2.2.2.1.1
  have hb := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)
  have hf := framed_read S hx hA k _ hb
  rw [sheet_square (regular hr) D₀ U₀ V₀ i j x r s α₀ l w ha,he,hf,hc]
  rw [real_entry Y _ _ _ _ R L _ _ _ _ (hu r) (hu s) (hv 0) (hv 1),hd,mul_assoc]
  rfl

end Mixed

end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
