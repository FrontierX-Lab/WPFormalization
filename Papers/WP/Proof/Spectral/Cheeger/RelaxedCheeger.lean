import Papers.WP.Proof.Analysis.MetricRelaxation
import Papers.WP.Proof.Spectral.ActualQuotientPDE

/-! Actual L1 relaxation, not a supplied isoperimetric function.
All values stay in ENNReal. Smooth/BV identification is a separate proposition
with no inhabitant. No paper conclusion or classical theorem is assumed here. -/
noncomputable section
set_option autoImplicit false
namespace WP.Analysis.RelaxedCheeger
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
universe u
variable {Q : Type u} [MetricSpace Q] [MeasurableSpace Q]

/-- Compactly supported Lipschitz functions in the actual real L1 space. -/
def CompactLipschitzL1 (μ : Measure Q) :=
  {f : Q → ℝ // HasCompactSupport f ∧
    (∃ K : ℝ≥0, LipschitzWith K f) ∧ MemLp f 1 μ}

def CompactLipschitzL1.toL1 {μ : Measure Q} (f : CompactLipschitzL1 μ) : Lp ℝ 1 μ :=
  f.property.2.2.toLp f.val

/-- The integral of the same fixed-point local slope used in MetricRelaxation. -/
def compactLipschitzVariation (μ : Measure Q) (f : CompactLipschitzL1 μ) : ℝ≥0∞ :=
  ∫⁻ x, MetricRelaxation.localSlope f.val x ∂μ

/-- L1 lower-semicontinuous relaxation on actual a.e.-classes. No sequence means
infinite variation. Identification with distributional BV is not built in. -/
def totalVariation (μ : Measure Q) (u : Lp ℝ 1 μ) : ℝ≥0∞ :=
  ⨅ f : ℕ → CompactLipschitzL1 μ,
    ⨅ _ : Tendsto (fun n => (f n).toL1) atTop (𝓝 u),
      Filter.liminf (fun n => compactLipschitzVariation μ (f n)) atTop

def BV (μ : Measure Q) : Set (Lp ℝ 1 μ) := {u | totalVariation μ u < ⊤}

/-- Perimeter is exactly the relaxed variation of the indicator's L1 class.
The finite-volume condition concerns membership in L1, not finite perimeter. -/
def perimeter (μ : Measure Q) (A : Set Q) (hA : MeasurableSet A) (hfin : μ A ≠ ⊤) :
    ℝ≥0∞ := totalVariation μ (indicatorConstLp 1 hA hfin (1 : ℝ))

/-- Finite-perimeter competitors of positive area at most half the total area.
The finite-perimeter restriction never converts an infinite value to zero. -/
def AdmissibleSet (μ : Measure Q) [IsFiniteMeasure μ] :=
  {A : Set Q // ∃ hA : MeasurableSet A,
    0 < μ A ∧ μ A ≤ μ univ / 2 ∧ perimeter μ A hA (measure_ne_top μ A) < ⊤}

def cheeger (μ : Measure Q) [IsFiniteMeasure μ] : ℝ≥0∞ :=
  ⨅ A : AdmissibleSet μ,
    perimeter μ A.val A.property.choose (measure_ne_top μ A.val) / μ A.val

/-- Real conversion has an explicit finite-value domain. There is no total
surface-to-real definition that sends infinite Cheeger constants to zero. -/
def finiteCheeger (μ : Measure Q) [IsFiniteMeasure μ] (_hfin : cheeger μ < ⊤) : ℝ :=
  (cheeger μ).toReal

end WP.Analysis.RelaxedCheeger

namespace WP.V5.Task2.CriticalMoving.Cheeger
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology
open WP.Analysis.RelaxedCheeger
open WP.Geometry.HyperbolicModel
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

/-- The quotient is exactly the actual operator's quotient, with its native
quotient metric and its actual descended hyperbolic area. -/
def actualBVCheeger : ℝ≥0∞ := cheeger (ActualPDE.surfaceArea Γ)

def realLift (ρ : ActualPDE.Surface Γ → ℝ) (z : ℂ) : ℝ :=
  if hz : 0 < z.im then ρ (OrbitSurface.projection Γ ⟨z, hz⟩) else 0

/-- Smooth compact separating hypersurfaces, expressed as global regular zero
levels. Domains may contain cusp ends. No geodesic-boundary restriction occurs.
Equality with every conventional smooth-domain presentation is still a bridge. -/
def IsSmoothCut (ρ : ActualPDE.Surface Γ → ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) (realLift Γ ρ) ActualPDE.upperHalfPlaneSet ∧
  (∀ z : ℍ, ρ (OrbitSurface.projection Γ z) = 0 →
    fderiv ℝ (realLift Γ ρ) (z : ℂ) ≠ 0) ∧
  IsCompact {x | ρ x = 0} ∧ MeasurableSet {x | 0 < ρ x} ∧
  0 < ActualPDE.surfaceArea Γ {x | 0 < ρ x} ∧
  ActualPDE.surfaceArea Γ {x | 0 < ρ x} ≤ ActualPDE.surfaceArea Γ univ / 2 ∧
  Measure.hausdorffMeasure 1 {x | ρ x = 0} < ⊤

/-- One-dimensional Hausdorff boundary length in the same intrinsic metric. -/
def smoothCheeger : ℝ≥0∞ :=
  ⨅ ρ : {ρ : ActualPDE.Surface Γ → ℝ // IsSmoothCut Γ ρ},
    Measure.hausdorffMeasure 1 {x | ρ.val x = 0} /
      ActualPDE.surfaceArea Γ {x | 0 < ρ.val x}

/-- Separate ordinary geometric-analysis obligation, not a proved bridge.
Completeness is explicit; no numerical cusp label supplies this hypothesis.
The literature supports smooth/BV equivalence, but its application also needs
native quotient metric/area and regular-level/length compatibility proofs. -/
def SmoothBVIdentificationTarget : Prop :=
  CompleteSpace (ActualPDE.Surface Γ) →
    actualBVCheeger Γ = smoothCheeger Γ

end WP.V5.Task2.CriticalMoving.Cheeger
