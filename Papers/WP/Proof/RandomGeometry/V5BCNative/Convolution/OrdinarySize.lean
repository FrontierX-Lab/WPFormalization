import Papers.WP.Proof.RandomGeometry.V5BCNative.RootEnvelope.All

/-! The scalar size law is the actual pushforward of the SAME ordinary pi/2
angle tree. Its atoms are f_m and its total mass is one only under the fixed
independently classical ordinary-probability premise. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.Convolution
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor ChildLaw RootEnvelope

def ordinarySizeLaw : Measure ℕ := ordinaryChildLaw.map nonrootLeaves

theorem ordinarySizeLaw_atom (m : ℕ) : ordinarySizeLaw {m} = ordinaryLeafMass m := by
  rw [ordinarySizeLaw,Measure.map_apply measurable_nonrootLeaves (measurableSet_singleton m)]
  rfl

instance ordinarySizeLaw_probability [IsProbabilityMeasure ordinaryChildLaw] :
    IsProbabilityMeasure ordinarySizeLaw := by
  unfold ordinarySizeLaw
  infer_instance

theorem ordinaryLeafMass_tsum [IsProbabilityMeasure ordinaryChildLaw] :
    ∑' m : ℕ, ordinaryLeafMass m = 1 := by
  have h := lintegral_countable' (μ := ordinarySizeLaw) (fun _ : ℕ => (1:ℝ≥0∞))
  simpa only [lintegral_one,one_mul,ordinarySizeLaw_atom,measure_univ] using h.symm

theorem ordinarySizeLaw_lintegral (f : ℕ → ℝ≥0∞) :
    (∫⁻ m, f m ∂ordinarySizeLaw) = ∑' m : ℕ, f m * ordinaryLeafMass m := by
  rw [lintegral_countable']
  simp only [ordinarySizeLaw_atom]

def arrayLeafCount (K : ℕ) (c : Fin K → FiniteTree) : ℕ := ∑ i : Fin K, (c i).1.numLeaves

theorem measurable_arrayLeafCount (K : ℕ) : Measurable (arrayLeafCount K) := by
  apply Finset.measurable_sum
  intro i _
  exact measurable_nonrootLeaves.comp (measurable_pi_apply i)

def sizeConvolution (K : ℕ) : Measure ℕ :=
  (Measure.pi (fun _ : Fin K => ordinaryChildLaw)).map (arrayLeafCount K)

def convolutionMass (K n : ℕ) : ℝ≥0∞ := sizeConvolution K {n}

instance sizeConvolution_probability [IsProbabilityMeasure ordinaryChildLaw] (K : ℕ) :
    IsProbabilityMeasure (sizeConvolution K) := by
  unfold sizeConvolution
  infer_instance

theorem convolutionMass_tsum [IsProbabilityMeasure ordinaryChildLaw] (K : ℕ) :
    ∑' n : ℕ, convolutionMass K n = 1 := by
  have h := lintegral_countable' (μ := sizeConvolution K) (fun _ : ℕ => (1:ℝ≥0∞))
  simpa only [lintegral_one,one_mul,convolutionMass,measure_univ] using h.symm

theorem sizeConvolution_zero : sizeConvolution 0 = Measure.dirac 0 := by
  have hf : arrayLeafCount 0 = fun _ => 0 := by funext c; simp [arrayLeafCount]
  rw [sizeConvolution,hf,Measure.map_const,Measure.pi_univ]
  simp

end WP.V5.Brownian.BC.Convolution
