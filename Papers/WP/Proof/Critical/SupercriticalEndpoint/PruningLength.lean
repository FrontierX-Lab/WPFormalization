import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The deterministic length cutoff in (Q.2). -/

namespace WP.V5.EndpointCuts

/-- The length threshold for cutting all short planar waists. -/
noncomputable def qPruningLength (n : ℕ) : ℝ := (Real.log ((n : ℝ) + 2))⁻¹

end WP.V5.EndpointCuts
