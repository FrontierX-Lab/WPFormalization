import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedIdealDualRelativeProj
import Papers.WP.Proof.AlgebraicGeometry.IntrinsicSymmetricProjProjectiveEmbedding

/-! The actual global construction has finite polynomial projective ambient
schemes on the original affine base charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{0}} [IsLocallyNoetherian X]
  [IsAffineHom (pullback.diagonal (terminal.from X))] (I : X.IdealSheafData)

private abbrev R (U : X.affineOpens) := Γ(X, U.val)

/-- The original affine base chart of the global ideal-dual Proj admits a
closed immersion into finite polynomial projective space over that same chart. -/
theorem actualIdealDualRelativeProj_chart_projectiveEmbedding (U : X.affineOpens) :
    ∃ (ι : Type) (_ : Finite ι)
      (j : pullback (actualIdealDualRelativeProj_toBase I) U.property.fromSpec ⟶
        Proj (MvPolynomial.homogeneousSubmodule ι (R U))),
      IsClosedImmersion j ∧
        j ≫ gradedProjToCoefficients (MvPolynomial.homogeneousSubmodule ι (R U)) =
          pullback.snd (actualIdealDualRelativeProj_toBase I) U.property.fromSpec := by
  let D := Module.Dual (R U) (I.ideal U)
  let : Module.Finite (R U) D := actualAffineIdealDual_finite I U
  obtain ⟨ι, hι, j, hj, hOver⟩ := intrinsicSymmetricProj_exists_finite_projective_embedding (R := R U) (M := D)
  let h := actualIdealDualRelativeProj_chart_isPullback I U
  let e := h.isoPullback
  refine ⟨ι, hι, e.inv ≫ j, inferInstance, ?_⟩
  rw [Category.assoc, hOver]
  exact h.isoPullback_inv_snd

end WP.AlgebraicGeometry.MarkedCurves
