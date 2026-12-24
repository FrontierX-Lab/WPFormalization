import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeRelativeAdjunctionOverlap

/-! The canonical actual node adjunction agrees with relative Kähler
differentials on every affine overlap where the two coordinates generate one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

open Algebra KaehlerDifferential TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable (C B : Type) [CommRing C] [CommRing B] (a : C)
private abbrev A := NodeTensor.CoordinateRing C a
private abbrev E := actualUniversalNodeNativeAdjunction C a
local instance etaleNodeSmoothOverlapRing : CommRing (A C a) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing C a))
variable [Algebra (A C a) B] [Algebra C B] [IsScalarTower C (A C a) B] [Algebra.Etale (A C a) B]

private abbrev X := algebraMap (A C a) B (actualNodeOrderedCoordinate C a 0)
private abbrev Y := algebraMap (A C a) B (actualNodeOrderedCoordinate C a 1)

/-- If the two actual coordinates generate one, the original fundamental
map is bijective on the actual relative Kähler module. -/
theorem actualEtaleNodeFundamentalDifferential_bijective_of_coordinates
    (u v : B) (huv : u * X C B a + v * Y C B a = 1) :
    letI := actualUniversalNodeNativeAdjunctionModule C a
    Function.Bijective (actualEtaleNodeFundamentalDifferential C a B) := by
  let := actualUniversalNodeNativeAdjunctionModule C a
  let f := actualEtaleNodeFundamentalDifferential C a B
  let p := actualEtaleNodeDifferentialProjection C a B
  let d := actualEtaleNodeDifferentialRelation C a B
  let e := actualEtaleNodeAdjunctionFrame C a B
  change Function.Bijective f
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨x, rfl⟩ := actualEtaleNodeDifferentialProjection_surjective C a B z
    change f (p x) = 0 at hz
    rw [actualEtaleNodeFundamentalDifferential_wedge (B := B) (C := C) (a := a)] at hz
    have h : rankTwoWedge x d = 0 := (map_eq_zero_iff e e.injective).mp hz
    have hx : x 0 * X C B a = x 1 * Y C B a := sub_eq_zero.mp h
    change x ∈ p.ker
    rw [actualEtaleNodeDifferentialProjection_ker]
    refine ⟨v * x 0 + u * x 1, ?_⟩
    ext i
    fin_cases i
    · change (v * x 0 + u * x 1) * Y C B a = x 0
      calc
        _ = v * x 0 * Y C B a + u * (x 1 * Y C B a) := by ring
        _ = x 0 * (u * X C B a + v * Y C B a) := by rw [← hx]; ring
        _ = _ := by rw [huv, mul_one]
    · change (v * x 0 + u * x 1) * X C B a = x 1
      calc
        _ = v * (x 0 * X C B a) + u * x 1 * X C B a := by ring
        _ = x 1 * (u * X C B a + v * Y C B a) := by rw [hx]; ring
        _ = _ := by rw [huv, mul_one]
  · intro z
    obtain ⟨s, rfl⟩ := e.surjective z
    refine ⟨p ![s * u, -(s * v)], ?_⟩
    change f (p ![s * u, -(s * v)]) = e s
    rw [actualEtaleNodeFundamentalDifferential_wedge (B := B) (C := C) (a := a)]
    apply congrArg e
    change (s * u) * X C B a - (-(s * v)) * Y C B a = s
    calc
      _ = s * (u * X C B a + v * Y C B a) := by ring
      _ = s := by rw [huv, mul_one]

/-- The original smooth-relative differentials are the native relative
adjunction line on the same affine smooth node overlap. -/
def actualEtaleNodeAdjunctionSmoothOverlapIso (u v : B) (huv : u * X C B a + v * Y C B a = 1) :
    letI := actualUniversalNodeNativeAdjunctionModule C a
    Ω[B⁄C] ≃ₗ[B] B ⊗[A C a] E C a := by
  letI := actualUniversalNodeNativeAdjunctionModule C a
  exact LinearEquiv.ofBijective (actualEtaleNodeFundamentalDifferential C a B)
    (actualEtaleNodeFundamentalDifferential_bijective_of_coordinates C B a u v huv)

end WP.AlgebraicGeometry.UniversalSmoothing
