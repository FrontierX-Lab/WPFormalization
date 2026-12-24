import Papers.WP.Proof.Geometry.Node.OriginalConicAdjunctionCharts

/-! The two complementary logarithmic numerators on the original marked
conic's Z chart cut out its original relative node ideal. -/

noncomputable section

set_option autoImplicit false

open Polynomial WP.Geometry.OriginalMarkedCartier WP.Geometry.ConicNativeExt
open scoped Polynomial.Bivariate

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K]

/-- Coefficients in the actual Z chart for the complementary branch
logarithmic differentials after multiplication by the moving mark equation. -/
def complementaryLogCoefficient (b : Bool) : markedZRing K :=
  let x := zCoordinate K 0
  let y := zCoordinate K 1
  if b then y * (1 - x) else x * (y - 1)

/-- On the original marked Z chart the complementary logarithmic coefficients
generate the ideal of the actual two node coordinates. -/
theorem complementaryLogCoefficients_span :
    Ideal.span {complementaryLogCoefficient K false, complementaryLogCoefficient K true} =
      Ideal.span {zCoordinate K 0, zCoordinate K 1} := by
  let x := zCoordinate K 0
  let y := zCoordinate K 1
  let J : Ideal (markedZRing K) := Ideal.span {x * (y - 1), y * (1 - x)}
  let I : Ideal (markedZRing K) := Ideal.span {x, y}
  change J = I
  have hx : x ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have hy : y ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have h₀ : x * (y - 1) ∈ J := Ideal.subset_span (Set.mem_insert _ _)
  have h₁ : y * (1 - x) ∈ J :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hUnit : IsUnit (x * y - 1) := by
    have h := (markedParameter_sub_one_unit K).map (zGround K)
    rw [map_sub, map_one, zGround_parameter] at h
    exact h
  let u := hUnit.unit
  have hxU : (u : markedZRing K) * x ∈ J := by
    change (↑hUnit.unit : markedZRing K) * x ∈ J
    rw [hUnit.unit_spec, show (x * y - 1) * x = x * (y - 1) - x * (y * (1 - x)) by ring]
    exact J.sub_mem h₀ (J.mul_mem_left x h₁)
  have hyU : (u : markedZRing K) * y ∈ J := by
    change (↑hUnit.unit : markedZRing K) * y ∈ J
    rw [hUnit.unit_spec, show (x * y - 1) * y = y * (x * (y - 1)) - y * (1 - x) by ring]
    exact J.sub_mem (J.mul_mem_left y h₀) h₁
  apply le_antisymm
  · change Ideal.span {x * (y - 1), y * (1 - x)} ≤ I
    rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨I.mul_mem_right (y - 1) hx, I.mul_mem_right (1 - x) hy⟩
  · change Ideal.span {x, y} ≤ J
    rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    constructor
    · change x ∈ J
      simpa only [← mul_assoc, Units.inv_mul, one_mul] using J.mul_mem_left ↑u⁻¹ hxU
    · change y ∈ J
      simpa only [← mul_assoc, Units.inv_mul, one_mul] using J.mul_mem_left ↑u⁻¹ hyU

private def nodeBivariateEvaluation : K[X][Y] →+* K :=
  (evalRingHom (0 : K)).comp (evalRingHom (0 : K[X]))

private theorem nodeBivariateEvaluation_ker :
    RingHom.ker (nodeBivariateEvaluation K) =
      Ideal.span {NodeAlgebra.innerX K, NodeAlgebra.outerY K} := by
  ext p
  rw [RingHom.mem_ker]
  simpa [nodeBivariateEvaluation, NodeAlgebra.innerX, NodeAlgebra.outerY] using
    (Polynomial.mem_span_C_X_sub_C_X_sub_C_iff_eval_eval_eq_zero
      (a := (0 : K)) (b := 0) (P := p)).symm

/-- Evaluation at the original conic's two simultaneous zero coordinates,
with the actual deleted-collision element `xy-1` inverted. -/
def markedZNodeEvaluation : markedZRing K →+* K :=
  IsLocalization.Away.lift (NodeSmoothing.parameterMap K X - 1)
    (g := nodeBivariateEvaluation K) (by
      rw [map_sub, map_one, NodeSmoothing.parameterMap_X]
      simp [nodeBivariateEvaluation, NodeAlgebra.innerX, NodeAlgebra.outerY])

private theorem markedZNodeEvaluation_algebraMap (p : K[X][Y]) :
    markedZNodeEvaluation K (algebraMap K[X][Y] (markedZRing K) p) = nodeBivariateEvaluation K p :=
  IsLocalization.Away.lift_eq _ _ _

/-- The actual Z chart ideal of the two node coordinates is the kernel
of evaluation at the common original zero-coordinate point. -/
theorem markedZNodeEvaluation_ker :
    RingHom.ker (markedZNodeEvaluation K) = Ideal.span {zCoordinate K 0, zCoordinate K 1} := by
  let M := Submonoid.powers (NodeSmoothing.parameterMap K X - 1)
  let : IsLocalization M (markedZRing K) :=
    inferInstanceAs (IsLocalization (Submonoid.powers _) (markedZRing K))
  have hMap : RingHom.ker (markedZNodeEvaluation K) =
      (RingHom.ker (nodeBivariateEvaluation K)).map (algebraMap K[X][Y] (markedZRing K)) := by
    apply le_antisymm
    · intro z hz
      obtain ⟨p, s, rfl⟩ := IsLocalization.exists_mk'_eq M z
      have hDenom := IsLocalization.map_units (markedZRing K) s
      have hZero := RingHom.mem_ker.mp hz
      have hProduct := congrArg (markedZNodeEvaluation K)
        (IsLocalization.mk'_spec (markedZRing K) p s)
      have hp : p ∈ RingHom.ker (nodeBivariateEvaluation K) := by
        apply RingHom.mem_ker.mpr
        simpa only [map_mul, hZero, zero_mul, markedZNodeEvaluation_algebraMap] using hProduct.symm
      apply (Ideal.unit_mul_mem_iff_mem _ hDenom).mp
      rw [IsLocalization.mk'_spec']
      exact Ideal.mem_map_of_mem _ hp
    · apply Ideal.map_le_iff_le_comap.mpr
      intro p hp
      change markedZNodeEvaluation K (algebraMap K[X][Y] (markedZRing K) p) = 0
      exact (markedZNodeEvaluation_algebraMap K p).trans (RingHom.mem_ker.mp hp)
  change RingHom.ker (markedZNodeEvaluation K) = Ideal.span
    {algebraMap K[X][Y] (markedZRing K) (NodeAlgebra.innerX K),
      algebraMap K[X][Y] (markedZRing K) (NodeAlgebra.outerY K)}
  rw [hMap, nodeBivariateEvaluation_ker, Ideal.map_span, Set.image_pair]

/-- The common zero scheme in the original Z chart has the ground field as its
coordinate ring, by the actual node evaluation. -/
def complementaryLogCoefficientQuotientEquiv :
    markedZRing K ⧸ Ideal.span {complementaryLogCoefficient K false,
      complementaryLogCoefficient K true} ≃+* K := by
  rw [complementaryLogCoefficients_span, ← markedZNodeEvaluation_ker]
  apply RingHom.quotientKerEquivOfSurjective
  intro a
  refine ⟨algebraMap K[X][Y] (markedZRing K) (C (C a)), ?_⟩
  simp [markedZNodeEvaluation_algebraMap, nodeBivariateEvaluation]

end WP.Geometry.GlobalConormal
