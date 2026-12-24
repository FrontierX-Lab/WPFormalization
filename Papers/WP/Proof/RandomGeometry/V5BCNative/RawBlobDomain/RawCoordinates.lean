import Papers.WP.Proof.RandomGeometry.V5BCNative.RedRootDomain.All

/-! Exact published BC corner coordinates (alpha,beta)=(pi-b,pi-a)
from the stored LEFT/RIGHT child types. The map is an actual involutive
unit-Jacobian measurable equivalence on every full angle array. -/
noncomputable section
open MeasureTheory Set
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

def rawAnglePair (ab : ℝ × ℝ) : ℝ × ℝ := (Real.pi-ab.2,Real.pi-ab.1)

theorem rawAnglePair_twice (ab : ℝ × ℝ) : rawAnglePair (rawAnglePair ab)=ab := by
  apply Prod.ext <;> dsimp [rawAnglePair] <;> ring

def rawAnglePairEquiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun := rawAnglePair
  invFun := rawAnglePair
  left_inv := rawAnglePair_twice
  right_inv := rawAnglePair_twice
  measurable_toFun := by change Measurable rawAnglePair; unfold rawAnglePair; fun_prop
  measurable_invFun := by change Measurable rawAnglePair; unfold rawAnglePair; fun_prop

theorem rawAnglePair_measurePreserving : MeasurePreserving rawAnglePair (volume : Measure (ℝ × ℝ)) volume := by
  exact ((Measure.measurePreserving_sub_left (volume : Measure ℝ) Real.pi).prod
    (Measure.measurePreserving_sub_left (volume : Measure ℝ) Real.pi)).comp
      Measure.measurePreserving_swap

def rawCoordinates (s : Shape) : Coordinates s ≃ᵐ Coordinates s :=
  MeasurableEquiv.piCongrRight (fun _ => rawAnglePairEquiv)

theorem rawCoordinates_apply (s : Shape) (x : Coordinates s) (i : Fin s.numNodes) :
    rawCoordinates s x i = rawAnglePair (x i) := rfl

theorem rawCoordinates_twice (s : Shape) (x : Coordinates s) :
    rawCoordinates s (rawCoordinates s x)=x := by
  funext i
  exact rawAnglePair_twice (x i)

theorem rawCoordinates_measurePreserving (s : Shape) :
    MeasurePreserving (rawCoordinates s) (angleVolume s) (angleVolume s) :=
  measurePreserving_pi (fun _ => (volume : Measure (ℝ × ℝ))) (fun _ => volume)
    (fun _ => rawAnglePair_measurePreserving)

theorem raw_first (l r : Shape) (x : Coordinates (.node () l r)) :
    firstAngles l r (rawCoordinates (.node () l r) x) = rawAnglePair (firstAngles l r x) := rfl

theorem raw_left (l r : Shape) (x : Coordinates (.node () l r)) :
    leftCoordinates l r (rawCoordinates (.node () l r) x) = rawCoordinates l (leftCoordinates l r x) := rfl

theorem raw_right (l r : Shape) (x : Coordinates (.node () l r)) :
    rightCoordinates l r (rawCoordinates (.node () l r) x) = rawCoordinates r (rightCoordinates l r x) := rfl

end WP.V5.Brownian.BC.CyclicReroot
