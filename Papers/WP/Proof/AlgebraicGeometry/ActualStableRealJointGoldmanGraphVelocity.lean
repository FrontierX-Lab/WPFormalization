import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanVelocityParameter

/-! Compute the projective velocity along the graph of a smooth parameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : E × ℝ → BorderedWP.MarkedRepresentation P L} {x : E} {s : ℝ}

theorem graph_velocity (hW : Regular W (x, s)) {t : E → ℝ}
    (ht : ContDiffAt ℝ 1 t x) (h₀ : t x = s)
    (hu : Regular (fun y => W (y, t y)) x) (v : E) :
    velocity hu v = velocity hW (v, fderiv ℝ t x v) := by
  let γ := Liouville.ray x v
  have hγ : γ 0 = x := ray_zero _ _
  have hd : HasDerivAt γ v 0 := ray_derivative _ _ _
  have ht' : HasDerivAt (t ∘ γ) (fderiv ℝ t x v) 0 := by
    have hm : HasFDerivAt t (fderiv ℝ t x) (γ 0) := by
      rw [hγ]
      exact (ht.differentiableAt one_ne_zero).hasFDerivAt
    exact hm.comp_hasDerivAt _ hd
  funext b
  apply (velocity_along hu γ hγ hd b).unique
  exact velocity_along hW (fun r => (γ r, t (γ r))) (by rw [hγ, h₀]) (hd.prodMk ht') b

theorem vertical_velocity (hW : Regular W (x, s)) {c : ℝ → Raw}
    (he : ∀ r, W (x, s + r) = c r) (hu : Regular c 0) :
    velocity hu 1 = velocity hW (0, 1) := by
  funext b
  apply (velocity_along hu id rfl (hasDerivAt_id _) b).unique
  have hs : HasDerivAt (fun r : ℝ => s + r) 1 0 := (hasDerivAt_id' _).const_add _
  apply (velocity_along hW (fun r => (x, s + r)) (by simp)
    ((hasDerivAt_const _ _).prodMk hs) b).congr
  exact Eventually.of_forall fun r => by simp only [Function.comp_apply, he, id_eq]

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
