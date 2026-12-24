import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveLinePositivePowerBasicOpens
import Papers.WP.Proof.AlgebraicGeometry.ActualReciprocalPoleMonicPerturbation

/-! The literal reciprocal coordinates on the inverse images of the
original projective-line opens. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}}

private abbrev O (i : Bool) := (linePolynomialChart K i).opensRange
private abbrev W := (lineOverlap K).opensRange

private lemma overlap_le_chart (i : Bool) : W (K := K) ≤ O (K := K) i := by
  change (lineOverlap K).opensRange ≤ O (K := K) i
  rw [lineOverlap_range]
  cases i
  · exact inf_le_left
  · exact inf_le_right

private lemma lineCoordinates_reciprocal :
    actualPoleRestrict (overlap_le_chart (K := K) false)
      (linePositivePowerChartCoordinate K false) *
      actualPoleRestrict (overlap_le_chart (K := K) true)
        (linePositivePowerChartCoordinate K true) = 1 := by
  have h := linePositivePower_chartUnit_pairs K 1
  change
    actualPoleRestrict (overlap_le_chart (K := K) true)
      (linePositivePowerChartCoordinate K true ^ 1) =
      linePositivePowerTransition K 1 * actualPoleRestrict (overlap_le_chart (K := K) false) 1 ∧
    actualPoleRestrict (overlap_le_chart (K := K) true) 1 =
      linePositivePowerTransition K 1 *
        actualPoleRestrict (overlap_le_chart (K := K) false)
          (linePositivePowerChartCoordinate K false ^ 1) at h
  simp only [pow_one, map_one, mul_one] at h
  rw [h.1, mul_comm]
  exact h.2.symm

/-- The preimages of the two original affine line charts cover the source.
Their actual coordinate sections are reciprocal, and either cuts out the
literal overlap by its basic open. -/
theorem actualFiniteProjection_reciprocalCoordinates (f : X ⟶ projectiveLine K) :
    let U := f ⁻¹ᵁ O (K := K) false
    let V := f ⁻¹ᵁ O (K := K) true
    let t := f.app (O (K := K) false) (linePositivePowerChartCoordinate K false)
    let z := f.app (O (K := K) true) (linePositivePowerChartCoordinate K true)
    U ⊔ V = ⊤ ∧ X.basicOpen t = U ⊓ V ∧
      actualPoleRestrict (show U ⊓ V ≤ U from inf_le_left) t *
        actualPoleRestrict (show U ⊓ V ≤ V from inf_le_right) z = 1 := by
  let U := f ⁻¹ᵁ O (K := K) false
  let V := f ⁻¹ᵁ O (K := K) true
  let t := f.app (O (K := K) false) (linePositivePowerChartCoordinate K false)
  let z := f.app (O (K := K) true) (linePositivePowerChartCoordinate K true)
  change U ⊔ V = ⊤ ∧ X.basicOpen t = U ⊓ V ∧ _
  have hCov : O (K := K) false ⊔ O (K := K) true = ⊤ := by
    have h : iSup (O (K := K)) = ⊤ := (lineTwoChartCover K).iSup_opensRange
    rwa [iSup_bool_eq, sup_comm] at h
  have hW : f ⁻¹ᵁ W (K := K) = U ⊓ V := by
    change f ⁻¹ᵁ (lineOverlap K).opensRange = U ⊓ V
    rw [lineOverlap_range, Scheme.Hom.preimage_inf]
  refine ⟨?_, ?_, ?_⟩
  · rw [show U ⊔ V = f ⁻¹ᵁ (O (K := K) false ⊔ O (K := K) true) from
      (Scheme.Hom.preimage_sup f).symm, hCov, Scheme.Hom.preimage_top]
  · change X.basicOpen (f.app (O (K := K) false) (linePositivePowerChartCoordinate K false)) = _
    rw [← Scheme.preimage_basicOpen]
    rw [show (projectiveLine K).basicOpen (linePositivePowerChartCoordinate K false) = W (K := K) by
      simpa using linePositivePowerChartCoordinate_basicOpen K false Nat.zero_lt_one, hW]
  · have hRec (D : X.Opens) (hD : D = f ⁻¹ᵁ W (K := K)) (hU : D ≤ U) (hV : D ≤ V) :
        actualPoleRestrict hU t * actualPoleRestrict hV z = 1 := by
      subst D
      have hMap (i : Bool) :
          actualPoleRestrict (f.preimage_mono (overlap_le_chart (K := K) i))
            (f.app (O (K := K) i) (linePositivePowerChartCoordinate K i)) =
          f.app (W (K := K))
            (actualPoleRestrict (overlap_le_chart (K := K) i)
              (linePositivePowerChartCoordinate K i)) :=
        (ConcreteCategory.congr_hom (f.naturality (homOfLE (overlap_le_chart (K := K) i)).op)
          (linePositivePowerChartCoordinate K i)).symm
      change actualPoleRestrict (f.preimage_mono (overlap_le_chart (K := K) false)) t *
        actualPoleRestrict (f.preimage_mono (overlap_le_chart (K := K) true)) z = 1
      rw [show t = f.app (O (K := K) false) (linePositivePowerChartCoordinate K false) from rfl,
        show z = f.app (O (K := K) true) (linePositivePowerChartCoordinate K true) from rfl,
        hMap, hMap, ← map_mul, lineCoordinates_reciprocal, map_one]
    exact hRec (U ⊓ V) hW.symm inf_le_left inf_le_right

end WP.AlgebraicGeometry.MarkedCurves
