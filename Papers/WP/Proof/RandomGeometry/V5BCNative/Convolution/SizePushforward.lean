import Papers.WP.Proof.RandomGeometry.V5BCNative.Convolution.FiniteMass

/-! The Nat-valued iid convolution input is the pushforward of the SAME
actual angle-tree children, with all product/sum identifications PROVED. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.Convolution
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor ChildLaw RootEnvelope

instance ordinarySizeLaw_sigmaFinite : SigmaFinite ordinarySizeLaw := by
  apply Measure.sigmaFinite_of_countable
    (Set.countable_range (fun n : ℕ => ({n} : Set ℕ)))
  · intro A hA
    obtain ⟨n,rfl⟩ := hA
    rw [ordinarySizeLaw_atom]
    exact lt_top_iff_ne_top.mpr (ordinaryLeafMass_ne_top n)
  · ext n
    simp

def coordinateSizes (K : ℕ) (c : Fin K → FiniteTree) : Fin K → ℕ := fun i => (c i).1.numLeaves

theorem measurable_coordinateSizes (K : ℕ) : Measurable (coordinateSizes K) := by
  apply measurable_pi_iff.mpr
  intro i
  exact measurable_nonrootLeaves.comp (measurable_pi_apply i)

theorem coordinateSizes_map (K : ℕ) :
    (Measure.pi (fun _ : Fin K => ordinaryChildLaw)).map (coordinateSizes K) =
      Measure.pi (fun _ : Fin K => ordinarySizeLaw) := by
  letI : SigmaFinite (ordinaryChildLaw.map nonrootLeaves) := ordinarySizeLaw_sigmaFinite
  exact Measure.pi_map_pi (fun _ : Fin K => measurable_nonrootLeaves.aemeasurable)

theorem measurable_nat_sum (K : ℕ) : Measurable (fun c : Fin K → ℕ => ∑ i, c i) := by
  apply Finset.measurable_sum
  intro i _
  exact measurable_pi_apply i

theorem sizeConvolution_eq_size_product (K : ℕ) :
    sizeConvolution K = (Measure.pi (fun _ : Fin K => ordinarySizeLaw)).map
      (fun c : Fin K → ℕ => ∑ i, c i) := by
  rw [← coordinateSizes_map,Measure.map_map (measurable_nat_sum K) (measurable_coordinateSizes K)]
  rfl

end WP.V5.Brownian.BC.Convolution
