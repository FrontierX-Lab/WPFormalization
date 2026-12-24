import Papers.WP.Proof.AlgebraicGeometry.ActualPencilDualBasis

/-! Restriction and principal opens for a varying coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.AlgebraicGeometry.CurveGenus
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift.Variation

open TrivSqZeroExt
open scoped DualNumber
variable {K : Type} [Field K] {X Y : Scheme.{0}}
    {q : X ⟶ Spec (CommRingCat.of K)} {p : Y ⟶ Spec (CommRingCat.of K[ε])}
    {j : Y ⟶ X} (H : IsPullback j p q (Spec.map (CommRingCat.ofHom (algebraMap K K[ε]))))

open WP.AlgebraicGeometry.MarkedCurves.SocleCover
variable {U V : X.Opens} (hu : IsAffineOpen U)

def jet (x u : Γ(X, U)) : Γ(Y, j ⁻¹ᵁ U) := expand H hu ⟨x, u⟩

theorem jet_eq (x u : Γ(X, U)) :
    jet H hu x u = j.app U x + j.app U u * affineGroundConstants p (j ⁻¹ᵁ U) ε :=
  expand_apply _ _ _

theorem jet_res (hv : IsAffineOpen V) (h : V ≤ U) (x u : Γ(X, U)) :
    res (j.preimage_mono h) (jet H hu x u) = jet H hv (res h x) (res h u) := by
  have e := congrArg (fun a : CommRingCat.of K[ε] ⟶ Γ(Y, j ⁻¹ᵁ V) => a ε)
    (affineGroundConstants_restrict p (j.preimage_mono h))
  rw [jet_eq, map_add, map_mul, jet_eq, app_res, app_res]
  exact congrArg (fun z => _ + _ * z) e

private theorem same_unit {A : Type} [CommRing A] (x z : A) (hz : z * z = 0) :
    IsUnit (x + z) ↔ IsUnit x := by
  have step (a b : A) (hb : b * b = 0) (ha : IsUnit a) : IsUnit (a + b) := by
    obtain ⟨t, ht⟩ := isUnit_iff_exists_inv.mp ha
    apply isUnit_iff_exists_inv.mpr
    refine ⟨t * (1 - b * t), ?_⟩
    rw [← mul_assoc, add_mul, ht]
    linear_combination -(t ^ 2) * hb
  refine ⟨fun h => ?_, step x z hz⟩
  simpa using step (x + z) (-z) (by simpa using hz) h

theorem jet_basic (x u : Γ(X, U)) : Y.basicOpen (jet H hu x u) = j ⁻¹ᵁ X.basicOpen x := by
  rw [jet_eq, Scheme.preimage_basicOpen]
  let z := j.app U u * affineGroundConstants p (j ⁻¹ᵁ U) ε
  have hz : z * z = 0 := by
    dsimp [z]
    rw [mul_mul_mul_comm, ← map_mul, ← map_mul, DualNumber.eps_mul_eps, map_zero, mul_zero]
  apply SetLike.ext
  intro y
  by_cases h : y ∈ j ⁻¹ᵁ U
  · rw [Scheme.mem_basicOpen _ _ _ h, Scheme.mem_basicOpen _ _ _ h, map_add]
    apply same_unit
    rw [← map_mul, hz, map_zero]
  · exact iff_of_false (fun hy => h (Y.basicOpen_le _ hy)) (fun hy => h (Y.basicOpen_le _ hy))

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Variation
