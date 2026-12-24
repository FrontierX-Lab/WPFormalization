import Papers.WP.Proof.Local.GenuineCutModuli.ActualWeilPeterssonModuliFamily
import Papers.WP.Proof.Local.GenuineCutModuli.ActualReferenceWPMeasureUniqueness
import Papers.WP.Proof.Local.GenuineCutModuli.ActualReferenceWPProbabilityFamily

/-! The joint law uses exactly the fixed-slice measures of the chosen
actual total WP geometry. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory
open WP WP.External
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

namespace WP.V5.GenuineChildCut

/-- Every original labelled boundary face has a Markov kernel from
the literal fixed-slice measures of the chosen total WP family. -/
theorem exists_actualWPStableMarkovKernel (g n : ℕ) (st : Stable g n) (Z : Set (Fin n)) :
    let P := actualWPPeripheral g n st
    let ν (L : LengthFace n Z) := actualWPStableMeasure g n st L.val L.nonnegative
    ∃ K : Kernel (LengthFace n Z) (TotalModuli P Z), IsMarkovKernel K ∧
      ∀ L, K L = (((ν L) univ)⁻¹ • ν L).map (moduliSlice P L) ∧
        (K L).map (actualTotalModuliLength P Z) = Measure.dirac L := by
  let P := actualWPPeripheral g n st
  obtain ⟨F, ν, K, hK, hChart, hRead⟩ :=
    exists_actual_reference_WP_markov_kernel (actualWPPants g n st) Z
  refine ⟨K, hK, fun L => ⟨?_, (hRead L).2⟩⟩
  obtain ⟨O⟩ := (hChart L).1
  obtain ⟨O'⟩ := actualWPStableMeasure_orbifold g n st L.val L.nonnegative
  have he := actual_reference_fixed_WP_measure_unique L.nonnegative
    (actualGeometricMarkingGroup P) O O'
  rw [(hRead L).1, he]

end WP.V5.GenuineChildCut
