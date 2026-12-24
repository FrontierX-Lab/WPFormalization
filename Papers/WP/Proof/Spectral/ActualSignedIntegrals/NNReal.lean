import Papers.WP.Proof.Spectral.ActualSignedIntegrals.Support

/-! OWN nonnegative-carrier transport, only AFTER actual negative mass0.
The real and NNReal spaces are related by proved measure embedding identities. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane Topology NNReal ENNReal
namespace WP.V5.Stage1.RegularizedHeat.SignedIntegrals
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Stage1.RegularizedHeat.ActualSignedRadon

lemma nonnegative_map_back (mu : Measure ℝ) (hz : mu (Iio 0)=0) :
    (mu.map Real.toNNReal).map ((↑) : ℝ≥0→ℝ)=mu := by
  rw [Measure.map_map NNReal.continuous_coe.measurable continuous_real_toNNReal.measurable]
  have ha : ∀ᵐx ∂mu,0≤x := by
    rw [ae_iff]
    simp only [not_le]
    change mu (Iio 0)=0
    exact hz
  have he : (fun x : ℝ=>(Real.toNNReal x:ℝ))=ᵐ[mu] id := by
    filter_upwards [ha] with x hx
    exact Real.coe_toNNReal x hx
  change mu.map (fun x : ℝ=>(Real.toNNReal x:ℝ))=mu
  simpa only [Measure.map_id] using Measure.map_congr he

lemma nonnegative_map_locallyFinite (mu : Measure ℝ) [IsLocallyFiniteMeasure mu]
    (hz : mu (Iio 0)=0) : IsLocallyFiniteMeasure (mu.map Real.toNNReal) := by
  refine ⟨fun x=>⟨Iio (x+1),Iio_mem_nhds (lt_add_one x),?_⟩⟩
  rw [Measure.map_apply continuous_real_toNNReal.measurable measurableSet_Iio]
  have hs : Real.toNNReal ⁻¹' Iio (x+1)⊆Iio 0 ∪ Icc 0 ((x+1:ℝ≥0):ℝ) := by
    intro r hr
    by_cases hn:r<0
    · exact Or.inl hn
    · apply Or.inr
      refine ⟨le_of_not_gt hn,?_⟩
      exact (Real.le_coe_toNNReal r).trans (NNReal.coe_lt_coe.mpr hr).le
  apply (measure_mono hs).trans_lt
  apply (measure_union_le _ _).trans_lt
  rw [hz,zero_add]
  exact isCompact_Icc.measure_lt_top

/-- No negative mass is silently assigned to0: the exact0-mass premise is
proved on both actual pieces before this constructor is instantiated. -/
def nonnegativeToNNReal (p : WP.Probability.LocallyFiniteRadonMeasure ℝ)
    (hz : p.toMeasure (Iio 0)=0) : WP.Probability.LocallyFiniteRadonMeasure ℝ≥0 := by
  let : IsLocallyFiniteMeasure (p.toMeasure.map Real.toNNReal):=
    nonnegative_map_locallyFinite p.toMeasure hz
  exact ⟨p.toMeasure.map Real.toNNReal,inferInstance,inferInstance⟩

def actualNNRealPair
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ≠⊤) :
    WP.Probability.RadonDifferencePair ℝ≥0 :=
  (nonnegativeToNNReal (actualSignedRadonPair Γ C E hG hE hf).1
      (actual_pair_negative_zero Γ C E hG hE hf).1,
    nonnegativeToNNReal (actualSignedRadonPair Γ C E hG hE hf).2
      (actual_pair_negative_zero Γ C E hG hE hf).2)

def actualNNRealSigned
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ≠⊤) :
    WP.Probability.LocallyFiniteSignedRadonMeasure ℝ≥0 :=
  WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0
    (actualNNRealPair Γ C E hG hE hf)

theorem actualNNRealPair_embed
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ≠⊤) :
    ((actualNNRealPair Γ C E hG hE hf).1.toMeasure.map ((↑):ℝ≥0→ℝ)=
      (actualSignedRadonPair Γ C E hG hE hf).1.toMeasure) ∧
    ((actualNNRealPair Γ C E hG hE hf).2.toMeasure.map ((↑):ℝ≥0→ℝ)=
      (actualSignedRadonPair Γ C E hG hE hf).2.toMeasure) :=
  ⟨nonnegative_map_back _ (actual_pair_negative_zero Γ C E hG hE hf).1,
    nonnegative_map_back _ (actual_pair_negative_zero Γ C E hG hE hf).2⟩

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)

/-- The point spectrum with full multiplicity and the positive part of
 the actual continuous scattering density, pushed to nonnegative energy. -/
def actualPositiveEnergyMeasure
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) :
    Measure ℝ≥0 :=
  (PartialSpectral.pointSpectralMeasure (ActualOperator.laplacian Γ hG) +
    (volume.withDensity (fun r => ENNReal.ofReal (max (actualContinuousDensity Γ C E r) 0))).map
      spectralEnergy).map Real.toNNReal

/-- The negative part of the actual continuous scattering density and the
 quarter-energy threshold term, pushed to nonnegative energy. -/
def actualNegativeEnergyMeasure : Measure ℝ≥0 :=
  ((volume.withDensity (fun r => ENNReal.ofReal (max (-actualContinuousDensity Γ C E r) 0))).map
    spectralEnergy + Real.toNNReal (-actualThreshold Γ C E) •
      Measure.dirac (1 / 4 : ℝ)).map Real.toNNReal

/-- Certifying Radon regularity and support leaves both measures exactly
 as given by their point, continuous, and threshold formulas. -/
theorem actualNNRealPair_energy_measures
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    (actualNNRealPair Γ C E hG hE hf).1.toMeasure = actualPositiveEnergyMeasure Γ C E hG ∧
    (actualNNRealPair Γ C E hG hE hf).2.toMeasure = actualNegativeEnergyMeasure Γ C E :=
  ⟨rfl, rfl⟩

end WP.V5.Stage1.RegularizedHeat.SignedIntegrals
