import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPeripheral

/-! The marked holonomy and labelled physical ends on one side of a separating cut. -/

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

open BorderedWP
open scoped Matrix.Norms.Elementwise

variable {n : ℕ} {R : CofiniteSurfaceGroup}

structure SingleChamber (P : PeripheralSystem R.val n) (a : PSLAxis R.val)
    (c : CutComponent a) (k : ℕ) where
  hk : 3 ≤ k
  T : CofiniteSurfaceGroup
  Q : PeripheralSystem T.val k
  pos : ∀ j, PositiveParabolicPSL (Q.generator j : PSL2)
  L : Fin k → ℝ
  ρ : BorderedWP.MarkedRepresentation Q L
  f : Deck T.val ≃* componentStabilizer a c
  proj : ∀ w, ρ.val.hom w = ((f w).val : PSL2)
  j : Fin k
  length_pos : 0 < L j
  length_zero : ∀ i, i ≠ j → L i = 0
  cuff : ∃ d : componentStabilizer a c,
    (f (Q.generator j)).val = d.val * a.deck * d.val⁻¹ ∨
    (f (Q.generator j)).val = d.val * a.deck⁻¹ * d.val⁻¹
  periph : ∀ i, i ≠ j → Peripheral P (f (Q.generator i)).val

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
