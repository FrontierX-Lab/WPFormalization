import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeNodeResidual
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticShortPair
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePinchMetric

/-! The Chern classes of the two node factors in the actual genus-three pairing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.AlgebraicGeometry.UniversalSmoothing.GRR

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K B : Type} [Field K] [CommRing B] [Algebra K B]
local notation "k" => Spec (CommRingCat.of K)
local notation:max "pt " A:max => Spec (CommRingCat.of A)

open ComplexEtale ComplexEtale.Pieces StableReal.Joint WP.Geometry.Cohomology
open StableReal.Joint.Sparse Descendant

variable {g n : ℕ} (r : 2 < 2 * g + (n + 2))

def nodeChern (s : Bool) : Carrier r := by
  let _ := finiteType r
  exact DirectSum.of (charts r).C.evenClass 1
    (nodeConnection (cutoffs r) (comparisons r) s).firstChernQuotient

theorem node_chern (s : Bool) : nodeChern r s = marked r (Pinch.slot n s) := by
  let _ := finiteType r
  exact congrArg (DirectSum.of (charts r).C.evenClass 1)
    ((nodeConnection (cutoffs r) (comparisons r) s).firstChernQuotient_eq
      (connections r (Pinch.slot n s)))

private theorem stable : 2 < 2 * 3 + (0 + 2) := by decide
local instance : CommRing (Carrier stable) := ring stable
local instance : Algebra ℝ (Carrier stable) := algebra stable

def orderedNodeClass : Carrier stable :=
  let p := nodeChern stable false
  let q := nodeChern stable true
  Cubic.symmetricEight (p + q) (p * q)

theorem ordered_node_class : orderedNodeClass = Cubic.loopClass := by
  rw [orderedNodeClass,Cubic.loop_symmetric]
  simp only [node_chern,Pinch.slot,Bool.false_eq_true,↓reduceIte]

set_option synthInstance.maxHeartbeats 100000 in
-- The two atlases use different proofs of the same stability inequality.
theorem ordered_node_todd :
    (∑ i ∈ Finset.range 9, (Cubic.Todd.node i (8-i) : ℝ) • Cubic.loopPowers i (8-i)) =
      (Cubic.Todd.line 10 : ℝ) • orderedNodeClass := by
  rw [ordered_node_class,Cubic.loop_symmetric,Cubic.todd_node_class]

theorem ordered_node_pairing {N : ℕ} (U : (domains stable).FiniteCover N) :
    pairing stable U orderedNodeClass = 95800320 * Cubic.toddDegree := by
  rw [ordered_node_class,Cubic.loop_symmetric,Cubic.loop_pair_symmetric]

theorem ordered_node_residual {N : ℕ} (U : (domains stable).FiniteCover N) :
    3 / 5 * pairing stable U orderedNodeClass =
      251 / 107520 - 3456 * cut geometricPsi 5 [7,6,3] 2 := by
  rw [ordered_node_class,Cubic.loop_symmetric,← Cubic.loop_weighted,
    Quintic.Sixteen.residual_cut]

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
