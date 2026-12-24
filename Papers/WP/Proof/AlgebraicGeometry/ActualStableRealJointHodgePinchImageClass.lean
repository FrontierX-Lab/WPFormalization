import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePinchImageTrace
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePinchClass

/-! Pair the two Chern classes read at the singular fibres of the genus-four atlas. -/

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

open ComplexEtale ComplexEtale.Pieces StableReal.Joint
open StableReal.Joint.Sparse WP.Geometry.Cohomology Descendant

private theorem st : 2 < 2 * 3 + (0 + 2) := by decide
private theorem raised : 2 < 2 * (3 + 1) + 0 := by decide

local instance : CommRing (Carrier st) := ring st
local instance : Algebra ℝ (Carrier st) := algebra st

abbrev NodalImages := ∀ i x, NodeImage raised ((domains st).curve i x)

def actualImages : NodalImages := fun _ _ => atlasImage raised _

variable (X : NodalImages)

set_option synthInstance.maxHeartbeats 100000 in
-- Identify the even cohomology rings for the two proofs of stability.
def imageChern (s : Bool) : Carrier st := by
  let _ := finiteType st
  let m := imageMetric raised (P := domains st) X (cutoffs st) (comparisons st) s
  exact DirectSum.of (charts st).C.evenClass 1
    (chern (comparisons st) (Pinch.slot 0 s) m).firstChernQuotient

set_option synthInstance.maxHeartbeats 100000 in
-- Identify the even cohomology rings for the two proofs of stability.
theorem image_chern (s : Bool) : imageChern X s = nodeChern st s := by
  let _ := finiteType st
  unfold imageChern
  dsimp only
  rw [image_connection]
  rfl

set_option synthInstance.maxHeartbeats 100000 in
-- Identify the even cohomology rings for the two proofs of stability.
def imageClass : Carrier st :=
  let p := imageChern X false
  let q := imageChern X true
  Cubic.symmetricEight (p + q) (p * q)

set_option synthInstance.maxHeartbeats 100000 in
-- Identify the even cohomology rings for the two proofs of stability.
theorem image_class : imageClass X = orderedNodeClass := by
  simp only [imageClass,image_chern]
  rfl

variable {N : ℕ} (U : (domains st).FiniteCover N)

set_option synthInstance.maxHeartbeats 100000 in
-- Identify the even cohomology rings for the two proofs of stability.
theorem image_integral :
    pairing st U (imageClass X) = 95800320 * Cubic.toddDegree ∧
    3 / 5 * pairing st U (imageClass X) =
      251 / 107520 - 3456 * cut geometricPsi 5 [7,6,3] 2 := by
  rw [image_class]
  exact ⟨ordered_node_pairing U,ordered_node_residual U⟩

set_option synthInstance.maxHeartbeats 100000 in
-- Identify the even cohomology rings for the two proofs of stability.
theorem images_four_four :
    pairing st U (imageClass actualImages) = 0 ↔ Cubic.FourFour := by
  rw [image_class,ordered_node_class,Cubic.loop_symmetric,Cubic.loop_four_four]

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
