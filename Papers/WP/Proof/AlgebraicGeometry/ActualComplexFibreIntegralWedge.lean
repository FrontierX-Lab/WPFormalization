import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreSquareIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFourShuffleValue
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexRealPotential

/-! Projection with the actual shuffle wedge of the real Chern curvature. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

open WP.Geometry.Cohomology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Form (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E → E [⋀^Fin 2]→L[ℝ] ℝ

def coefficients (A : Form E) : Two E := fun u v x => A x ![u, v]

theorem read_hessian (J : E →L[ℝ] E) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    coefficients (extDeriv (dc J f)) = hessian J f := by
  funext u v x
  exact dc_two J hf.contDiffAt u v

theorem read_wedge (A B : Form E) (u v a b x : E) :
    twoTwo (coefficients A) (coefficients B) u v a b x =
      actualRealContinuousWedge 2 2 (A x) (B x) ![u, v, a, b] :=
  (Four.wedge _ _ _ _ _ _).symm

variable {J : E →L[ℝ] E} {A : Form (E × ℂ)} {f g : E × ℂ → ℝ}

local notation "a" => ver E 1
local notation "b" => ver E Complex.I

theorem project_wedge (hJ : ∀ u, J (J u) = -u) (h : Closed (product J) (coefficients A))
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hd : separated J f g (coefficients A))
    (hc : ∀ u v, HasCompactSupport (energy J f g (coefficients A) u v))
    (u v x : E) :
    hessian J (push (energy J f g (coefficients A) a b)) u v x =
      ∫ z : ℂ, actualRealContinuousWedge 2 2 (A (x, z)) (A (x, z))
        ![hor u, hor v, a, b] := by
  rw [project (map_zero J) hJ h hf hg hd hc]
  exact integral_congr_ae (Eventually.of_forall fun _ => read_wedge _ _ _ _ _ _ _)

/-- The product complex structure in a holomorphic chart of relative dimension one. -/
def prodJ (J : E →L[ℝ] E) : E × ℂ →L[ℝ] E × ℂ :=
  J.prodMap (ContinuousLinearMap.lsmul ℝ ℂ Complex.I)

theorem project_local_metric (hJ : ∀ u, J (J u) = -u)
    {m : E × ℂ → ℝ} (hm : ContDiff ℝ ∞ m)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hd : separated J f g (hessian (product J) m))
    (hc : ∀ u v, HasCompactSupport (energy J f g (hessian (product J) m) u v))
    (u v x : E) :
    let Ω := extDeriv (dc (prodJ J) m)
    hessian J (push (energy J f g (hessian (product J) m) a b)) u v x =
      ∫ z : ℂ, actualRealContinuousWedge 2 2 (Ω (x, z)) (Ω (x, z))
        ![hor u, hor v, a, b] := by
  dsimp only
  have he : coefficients (extDeriv (dc (prodJ J) m)) = hessian (product J) m :=
    read_hessian _ hm
  rw [← he] at hd hc ⊢
  apply project_wedge hJ _ hf hg hd hc
  rw [he]
  exact hessian_closed (product_neg hJ) hm

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
