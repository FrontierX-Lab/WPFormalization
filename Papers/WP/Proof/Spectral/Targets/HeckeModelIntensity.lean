import Papers.WP.Proof.Spectral.Targets.LiteralPointProcess
import Papers.WP.Proof.Spectral.V5HeckeStatements

/-! The model energy is fixed by the actual Hecke Poincare-series exponent.
Its identification with the bottom of the SAME actual two-parabolic quotient
operator is a separate classical target, not an arbitrary beta field. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving.Next
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal

abbrev Waist := {s : ℝ // 0 < s}

def modelEnergy (s : ℝ) : ℝ :=
  let d := heckeExponent (2 * Real.cosh (s / 4))
  d * (1 - d)

/-- Ordinary range proof about one fixed explicit function; no energy function
is assigned by this proposition. Its construction remains classical work. -/
def ModelEnergyRange : Prop := ∀ s : Waist,
  0 < modelEnergy s.val ∧ modelEnergy s.val < 1 / 4

def waistToEnergy (h : ModelEnergyRange) (s : Waist) : ActualOperator.LowEnergy :=
  ⟨modelEnergy s.val, (h s).1.le, (h s).2⟩

def waistIntensity (c : ℝ) : Measure Waist :=
  ((volume : Measure ℝ).comap (fun s : Waist => s.val)).withDensity
    (fun s => ENNReal.ofReal (c ^ 2 / (8 * Real.pi ^ 2) * Real.sinh (s.val / 2)))

def energyIntensity (c : ℝ) (h : ModelEnergyRange) : Measure ActualOperator.LowEnergy :=
  (waistIntensity c).map (waistToEnergy h)

def actualFunnelGroup (s : Waist) : Subgroup SL(2, ℝ) :=
  twoParabolicSLGroup (2 * Real.cosh (s.val / 4))

/-- Normal analytic certificates for a SPECIFIED actual group, with no spectral
formula or new result as a field. No instance or existence assertion is supplied. -/
structure ActualFunnelFamily : Prop where
  [discrete : ∀ s : Waist, DiscreteTopology (actualFunnelGroup s)]
  [free : ∀ s : Waist, IsCancelSMul (actualFunnelGroup s) ℍ]
  graph : ∀ s : Waist, PartialSpectral.GraphSingleValued
    (ActualOperator.closedDifferentialGraph (actualFunnelGroup s))

def actualFunnelEnergy (F : ActualFunnelFamily) (s : Waist) : ℝ :=
  letI := F.discrete s
  letI := F.free s
  sInf (PartialSpectral.realSpectrum
    (ActualOperator.laplacian (actualFunnelGroup s) (F.graph s)))

/-- INDEPENDENT CLASSICAL TARGET: the literal two-parabolic quotient is the
marked two-cusp one-funnel model and the Patterson--Sullivan relation identifies
its operator bottom with d(1-d). There is no inhabitant or admitted theorem here.
The relevant Task1 inputs are Soares uniformization and Patterson--Sullivan. -/
def FunnelEnergyIdentificationTarget (F : ActualFunnelFamily) : Prop :=
  ∀ s : Waist, actualFunnelEnergy F s = modelEnergy s.val

/-- Fixed intensity 2t dt on the source's closed nonnegative half-line. -/
def supercriticalIntensity : Measure ℝ≥0 :=
  ((volume : Measure ℝ).comap (fun t : ℝ≥0 => (t : ℝ))).withDensity
    (fun t => ENNReal.ofReal (2 * (t : ℝ)))

end WP.V5.Task2.CriticalMoving.Next
