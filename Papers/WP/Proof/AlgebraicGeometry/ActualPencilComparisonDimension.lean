import Papers.WP.Proof.AlgebraicGeometry.ActualPencilComparisonRank
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilTangentDimensionTest
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedEtaleAtlas

/-! Relative dimension over a fixed stable marked complex curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.Prestable
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift.Comparison

open PencilGrad Variation

local notation "K" => Spec (CommRingCat.of ℂ)

open scoped DualNumber

theorem comparison_dimension {g n : ℕ} (hr : 2 < 2 * g + n) (m : ℕ) {P : Scheme.{0}}
    (F : StableMarkedCurveFamily K g n)
    (C : MarkedChartSpan (𝟙 K) (models hr m).ground F (models hr m).family P)
    (hc : C.Universal) :
    SmoothOfRelativeDimension (m * (2 + m) + g * (3 + (m * 2 + g)) + (3 + (m * 2 + g)))
      C.left := by
  obtain ⟨Q, ⟨e⟩, _, ht, _⟩ := exists_actualStableChartPullback (𝟙 K) (models hr m).ground F
    (models hr m).family hr
  let B := MarkedChartSpan.represented e
  have ht' : LocallyOfFiniteType B.left := inferInstanceAs
    (LocallyOfFiniteType (Q.hom ≫ pullback.fst (𝟙 K) (models hr m).ground))
  obtain ⟨f, hf, _⟩ := C.exists_iso B hc (MarkedChartSpan.represented_universal e)
  have hft : LocallyOfFiniteType C.left := by rw [← hf]; infer_instance
  have hs : Smooth C.left := PencilSlice.smooth C.left (𝟙 K)
    (PencilSlice.ExistsExtension.condition (PencilGrad.extension hr m) hr C hc)
  apply (PencilSlice.tangent_iff_dimension C.left _).mpr
  intro R _ _ l hl he a
  exact comparison_rank C he a hc
    (IsPullback.of_hasPullback F.prestable.projection (Spec.algebraMap ℂ ℂ[ε]))

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Comparison
