import Papers.WP.Proof.Spectral.RegularizedHeatSource.SignedCompactHeatTransfer

/-! Names for the pointwise heat and compact-test observables in terms of
 the actual spectral measures and independent of their Radon certificates. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.RegularizedHeat.SignedIntegrals

open MeasureTheory
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)

abbrev actualNNRealPositiveMeasure
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) :
    Measure ℝ≥0 := actualPositiveEnergyMeasure Γ C E hG

abbrev actualNNRealNegativeMeasure : Measure ℝ≥0 := actualNegativeEnergyMeasure Γ C E

/-- The actual spectral measures are independent of their Radon certificates. -/
theorem actualNNRealPair_measures
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ Set.univ ≠ ⊤) :
    (actualNNRealPair Γ C E hG hE hf).1.toMeasure = actualNNRealPositiveMeasure Γ C E hG ∧
    (actualNNRealPair Γ C E hG hE hf).2.toMeasure = actualNNRealNegativeMeasure Γ C E :=
  actualNNRealPair_energy_measures Γ C E hG hE hf

end WP.V5.Stage1.RegularizedHeat.SignedIntegrals

namespace WP.V5.Stage1.RegularizedHeat

open Set MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.RegularizedHeat.SignedIntegrals
open scoped MatrixGroups UpperHalfPlane NNReal ENNReal CompactlySupported

universe u v w

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (hGraph : SourceGraphCertificates W)
  (E : SourceEisensteinFamily W hGraph)

/-- The complex heat transform of the actual regularized source measure. -/
def canonicalWpRegularizedHeat {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (z : ℂ) : ℂ :=
  if hs : WP.Stable g n then
    let l := sourceLift W g n hs X
    let C := (literalCuspData W hGraph).atlas g n hs X
    let μ := actualNNRealPositiveMeasure l.group C (E g n hs X) (hGraph g n hs X)
    let ν := actualNNRealNegativeMeasure l.group C (E g n hs X)
    (∫ x : ℝ≥0, heatTest z (x : ℝ) ∂μ) - (∫ x : ℝ≥0, heatTest z (x : ℝ) ∂ν)
  else 0

/-- The compact-test pairing with the actual regularized source measure. -/
def canonicalWpCompactSigned {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (F : C_c(ℝ≥0, ℝ)) : ℝ :=
  if hs : WP.Stable g n then
    let l := sourceLift W g n hs X
    let C := (literalCuspData W hGraph).atlas g n hs X
    let μ := actualNNRealPositiveMeasure l.group C (E g n hs X) (hGraph g n hs X)
    let ν := actualNNRealNegativeMeasure l.group C (E g n hs X)
    (∫ x : ℝ≥0, F x ∂μ) - (∫ x : ℝ≥0, F x ∂ν)
  else 0

variable (hE : SourceEisensteinIdentification W hGraph E)

theorem actualWpRegularizedHeat_eq_canonical {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (z : ℂ) :
    actualWpRegularizedHeat W hGraph E hE X z = canonicalWpRegularizedHeat W hGraph E X z := by
  by_cases hs : WP.Stable g n
  · simp only [actualWpRegularizedHeat, canonicalWpRegularizedHeat, dite_eq_left hs]
  · simp only [actualWpRegularizedHeat, canonicalWpRegularizedHeat, dite_eq_right hs]

theorem actualWpCompactSigned_eq_canonical {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (F : C_c(ℝ≥0, ℝ)) :
    actualWpCompactSigned W hGraph E hE X F = canonicalWpCompactSigned W hGraph E X F := by
  by_cases hs : WP.Stable g n
  · simp only [actualWpCompactSigned, canonicalWpCompactSigned, dite_eq_left hs]
  · simp only [actualWpCompactSigned, canonicalWpCompactSigned, dite_eq_right hs]

end WP.V5.Stage1.RegularizedHeat
