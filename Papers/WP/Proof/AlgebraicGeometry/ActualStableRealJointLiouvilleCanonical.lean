import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleGauge

/-! The canonical curvature of a metric given by local logarithms on a relative cover. -/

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
variable {C} (A : Curvature C)



def Transition (C : Relative.Cover ι J x) (φ : ι → E × ℂ → ℝ) : Prop :=
  ∀ i j z, z ∈ (C.change i j).coord.source →
    Gauge (prodJ J) (φ i) (φ j) (C.change i j).F (x, z)

variable (hJ : ∀ u, J (J u) = -u) {φ : ι → E × ℂ → ℝ}
    (hs : ∀ i, ContDiff ℝ ∞ (φ i)) (ht : Transition C φ)

def canonical : Curvature C where
  form i := extDeriv (dc (prodJ J) (-φ i))
  closed i := by
    have h : ContDiff ℝ ∞ (-φ i) := (hs i).neg
    rw [read_hessian (prodJ J) h]
    exact hessian_closed (product_neg hJ) h
  agree i j z hz u v := by
    have h (i) : ContDiff ℝ ∞ (-φ i) := (hs i).neg
    rw [read_hessian (prodJ J) (h i),read_hessian (prodJ J) (h j),
      hessian_opposite,hessian_opposite]
    exact congrArg Neg.neg (gauge_pull (ht i j z hz) (hs _) (hs _)
      ((C.change i j).smooth z hz) ((C.change i j).linear z hz) u v)

theorem canonical_coeff (i : ι) (u v p : E × ℂ) :
    coefficients ((canonical hJ hs ht).form i) u v p =
      -hessian (product J) (φ i) u v p := by
  have h : ContDiff ℝ ∞ (-φ i) := (hs i).neg
  rw [canonical,read_hessian (prodJ J) h,hessian_opposite]
  rfl

theorem canonical_hyperbolic
    (h : ∀ i z, locus C i z → HalfPlaneMetric (φ i) (x, z)) :
    Hyperbolic (canonical hJ hs ht) φ :=
  hyperbolic_of_half_plane _ hs h fun i _ _ u v => canonical_coeff hJ hs ht i u v _

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
