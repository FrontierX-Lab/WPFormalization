import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeWedge

/-! Compact support and integration of the Hessian of a weighted scalar
against a closed form of type (1,1). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Relative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {J : E →L[ℝ] E} {x : E}
local notation "a" => ver E 1
local notation "b" => ver E Complex.I

variable {f : E × ℂ → ℝ} {A : Form (E × ℂ)} (u v : E)

theorem smooth (hf : ContDiff ℝ ∞ f) (h : Closed (product J) (coefficients A)) :
    ContDiff ℝ ∞ (wedge J f A u v) := by
  have he (r s : E × ℂ) : ContDiff ℝ ∞ (hessian (product J) f r s) :=
    contDiff_const.mul ((smooth_dir (smooth_dir hf _) _).sub (smooth_dir (smooth_dir hf _) _))
  have hm (r s t w : E × ℂ) :
      ContDiff ℝ ∞ (hessian (product J) f r s * coefficients A t w) :=
    (he r s).mul (h.smooth t w)
  exact (((((hm _ _ _ _).sub (hm _ _ _ _)).add (hm _ _ _ _)).add
    (hm _ _ _ _)).sub (hm _ _ _ _)).add (hm _ _ _ _)

theorem vanishes {p : E × ℂ} (hh : f =ᶠ[𝓝 p] 0) :
    wedge J f A u v p = 0 := by
  simp only [wedge, twoTwo, congr _ hh]
  have hz (d : E × ℂ) : dir d (0 : E × ℂ → ℝ) = 0 := by
    funext y
    simp [dir]
  simp [hessian, hz]

theorem test (hf : Test f) (h : Closed (product J) (coefficients A)) :
    Test (wedge J f A u v) := by
  refine ⟨smooth u v hf.smooth h, ?_⟩
  apply IsCompact.of_isClosed_subset (show IsCompact (tsupport f) from hf.compact)
    (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport _)
  intro p hp
  by_contra he
  exact hp (vanishes u v (notMem_tsupport_iff_eventuallyEq.mp he))

theorem push_one (hf : Test f) (h : Closed (product J) (coefficients A)) (y : E) :
    hessian J (push (f * coefficients A a b)) u v y =
      ∫ z, wedge J f A u v (y, z) := by
  have ht (r s : E × ℂ) : Test (mult f (coefficients A) r s) :=
    ⟨hf.smooth.mul (h.smooth r s), hf.compact.mul_right⟩
  have he : mult f (coefficients A) (product J a) (product J b) =
      mult f (coefficients A) a b := by rw [mult, h.type]; rfl
  rw [show f * coefficients A a b = mult f (coefficients A) a b from rfl,
    ← push_hessian J (map_zero J) ht he, push]
  exact integral_congr_ae (Eventually.of_forall fun z => h.hessian_mult hf.smooth _ _ _ _ (y, z))

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
