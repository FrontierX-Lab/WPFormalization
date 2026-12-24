import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMixedTangent

/-! The two real fibre columns give the oriented determinant of the parameter change. -/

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


variable {S : Forget.Fibre.System (forget hr) (targetCurve hr j x)} (k : Fin S.size)

local notation "K₀" => Forget.Fibre.System.disk S k
local notation "P₀" => Forget.Fibre.System.charts S S₀
variable [Smooth (targetCurve hr j x).prestable.projection]


variable (v : RealModel 1)
variable (B : Forget.Fibre.Lift hr (targetCurve hr j x))
local notation "R₁" => refineSlice hr i j x l S k


namespace Mixed

variable {β : (realDiagram (arrows hr)).forms 4} {a b : Fin (2 * WP.dimension g n)}

local notation "f₀" => sheet (regular hr) D₀ U₀ V₀ β i j x a b l


open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
variable {d : ℕ} {f : Model d → ℝ} {p : Model d}
    (Y : Symbol f p) (u v₀ : Model d)


local notation "ε" => Pi.basisFun ℝ (Fin 2)

theorem axis_det (L : RealModel 1 →L[ℝ] RealModel 1) :
    L.det = (axisR (L (ε 0))).re * (axisR (L (ε 1))).im -
      (axisR (L (ε 0))).im * (axisR (L (ε 1))).re := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix ε, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr]
  have h (r : RealModel 1) : axisR r = (r 0 : ℂ) + (r 1 : ℂ) * Complex.I := rfl
  simp only [h,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_I_re,Complex.mul_I_im,neg_zero,add_zero,zero_add]
  rw [mul_comm (L (ε 0) 1)]
  rfl

theorem real_entry {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : Y.Index) (z : ℂ) (R : E →L[ℝ] Model d × ℂ)
    (L : RealModel 1 →L[ℝ] RealModel 1) (e₁ e₂ a₁ a₂ : E)
    (h₁ : (R e₁).1 = u) (h₂ : (R e₂).1 = v₀)
    (ha : R a₁ = ver (Model d) (axisR (L (ε 0))))
    (hb : R a₂ = ver (Model d) (axisR (L (ε 1)))) :
    let ω₁ := localForm Y r z
    let α := ω₁.compContinuousLinearMap R
    actualRealContinuousWedge 2 2 α α ![e₁,e₂,a₁,a₂] =
      L.det * entry Y u v₀ r z := by
  intro ω₁ α
  unfold α
  rw [actualRealContinuousWedge_compContinuousLinearMap,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have e : R ∘ ![e₁,e₂,a₁,a₂] =
      ![R e₁,R e₂,ver (Model d) (axisR (L (ε 0))),
        ver (Model d) (axisR (L (ε 1)))] := by
    funext t
    fin_cases t
    · rfl
    · rfl
    · exact ha
    · exact hb
  rw [e]
  let G := (actualRealContinuousWedge 2 2 ω₁ ω₁).toAlternatingMap
  have ht := Relative.vertical G (R e₁) (R e₂) (axisR (L (ε 0))) (axisR (L (ε 1)))
  rw [Relative.horizontal,← axis_det,h₁,h₂] at ht
  exact ht

end Mixed

end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
