import Papers.WP.Proof.Statements.ParameterDefinitions

noncomputable section
namespace WP.V5.DenseGeometry

/-- The differential operator D-1 on the actual scalar planar series. -/
def eulerMinusIdentity (f : ℝ → ℝ) (x : ℝ) : ℝ := euler f x - f x

end WP.V5.DenseGeometry
