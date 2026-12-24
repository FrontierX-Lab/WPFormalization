import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreDensityConformal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleFibre

/-! The relative square and vertical curvature have the same density on overlaps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory
open scoped Real
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

namespace Physical

open scoped ComplexConjugate
open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Liouville
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open Holonomy.Goldman

open WP.Geometry.Cohomology
open Relative

variable {ι : Type} [Fintype ι] {J : E →L[ℝ] E} {x : E} (C : Relative.Cover ι J x)

local notation "a₀" => ver E 1
local notation "b₀" => ver E Complex.I
local notation "Z" => (ver E 1, ver E Complex.I)
variable {C} (A : Curvature C) {i j : ι} {z : ℂ}


def second (u v : E) (i : ι) (z : ℂ) :=
  twoTwo (coefficients (A.form i)) (coefficients (A.form i))
    (hor u) (hor v) a₀ b₀ (x, z)

theorem second_change (u v : E) (hz : z ∈ (C.change i j).coord.source) :
    second A u v i z = |(fderiv ℝ (C.change i j).coord z).det| *
      second A u v j ((C.change i j).coord z) := by
  let T := C.change i j
  let D := fderiv ℝ T.F (x, z)
  have hp : second A u v i z =
      twoTwo (coefficients (A.form j)) (coefficients (A.form j))
        (D (hor u)) (D (hor v)) (D a₀) (D b₀) (T.F (x, z)) := by
    simp only [second,twoTwo,A.agree i j z hz]
    rfl
  rw [hp, read_wedge, T.fibre z hz, second, read_wedge, (T.hol z hz).fderiv_restrictScalars ℝ]
  unfold D
  rw [T.normal hz, T.normal hz]
  have hv := volume_change (actualRealContinuousWedge 2 2 (A.form j (x, T.coord z))
    (A.form j (x, T.coord z))).toAlternatingMap (D (hor u)) (D (hor v)) (fderiv ℂ T.coord z)
  unfold D at hv
  rw [T.tangent hz, T.tangent hz] at hv
  exact hv

theorem first_change (hz : z ∈ (C.change i j).coord.source) :
    coefficients (A.form i) a₀ b₀ (x, z) = |(fderiv ℝ (C.change i j).coord z).det| *
      coefficients (A.form j) a₀ b₀ (x, (C.change i j).coord z) := by
  let T := C.change i j
  let W := A.form j (x, T.coord z)
  let V := W.toAlternatingMap.compLinearMap (ContinuousLinearMap.inr ℝ E ℂ).toLinearMap
  have hv (r s : ℂ) : V ![r,s] = W ![ver E r, ver E s] := by
    change W (⇑(ContinuousLinearMap.inr ℝ E ℂ) ∘ ![r,s]) = _
    congr 1
    funext k
    fin_cases k <;> rfl
  have he := Density.area V (fderiv ℂ T.coord z)
  rw [hv,hv] at he
  rw [A.agree i j z hz, T.fibre z hz,T.normal hz,T.normal hz,
    (T.hol z hz).fderiv_restrictScalars ℝ]
  exact he

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
