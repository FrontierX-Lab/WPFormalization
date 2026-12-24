import Papers.WP.Proof.Geometry.ActualFermiNeumann.ClassicalTargets.ActualEnergyTargets

/-! ONE UNINHABITED local classical target: completion and matching-trace
weak gluing on a period-one cylinder. It has no collar coefficient, extension
energy bound, spectral threshold, Neumann/star comparison, or random input.
The weak derivatives are the same explicit test/IBP predicate already used
by the actual quotient/domain form dictionaries. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace WP.V5.Stage1.FermiCollar.ClassicalTargets

def openCylinder (lo hi : ℝ) : Set Plane := {p | lo < p.1 ∧ p.1 < hi}

def cylinderCell (lo hi : ℝ) : Set Plane := Ioo lo hi ×ˢ Icc (0 : ℝ) 1

def cylinderMeasure (lo hi : ℝ) : Measure Plane := volume.restrict (cylinderCell lo hi)

def circleMeasure : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

def cylinderPeriodic (f : Plane → ℂ) : Prop := ∀ r theta : ℝ, f (r, theta + 1) = f (r, theta)

def cylinderDX (f : Plane → ℂ) (p : Plane) : ℂ := fderiv ℝ f p (1, 0)

def cylinderDY (f : Plane → ℂ) (p : Plane) : ℂ := fderiv ℝ f p (0, 1)

def cylinderH1Distance (lo hi : ℝ) (f gx gy u ux uy : Plane → ℂ) : ℝ≥0∞ :=
  eLpNorm (f - u) 2 (cylinderMeasure lo hi) +
    eLpNorm (gx - ux) 2 (cylinderMeasure lo hi) +
    eLpNorm (gy - uy) 2 (cylinderMeasure lo hi)

/-- This uses true smooth functions and true differential components; the
sequence contains no assumed weak energy or desired extension bound. -/
def smoothCylinderSequence (f : ℕ → Plane → ℂ) : Prop :=
  ∀ n, ContDiff ℝ 1 (f n) ∧ cylinderPeriodic (f n)

def cylinderH1Cauchy (lo hi : ℝ) (f : ℕ → Plane → ℂ) : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
    cylinderH1Distance lo hi (f m) (cylinderDX (f m)) (cylinderDY (f m))
      (f n) (cylinderDX (f n)) (cylinderDY (f n)) < ENNReal.ofReal epsilon

def cylinderH1Converges (lo hi : ℝ) (seq : ℕ → Plane → ℂ) (f gx gy : Plane → ℂ) : Prop :=
  Tendsto (fun n => cylinderH1Distance lo hi (seq n) (cylinderDX (seq n)) (cylinderDY (seq n))
    f gx gy) atTop (𝓝 0)

def cylinderTraceConverges (x : ℝ) (seq : ℕ → Plane → ℂ) (trace : ℝ → ℂ) : Prop :=
  Tendsto (fun n => eLpNorm (fun theta : ℝ => seq n (x, theta) - trace theta)
    2 circleMeasure) atTop (𝓝 0)

/-- A genuine H1 function and the two L2 traces, identified by actual smooth
H1 approximation. Trace values themselves are only meaningful a.e. -/
def hasCylinderH1Traces (lo hi : ℝ) (f gx gy : Plane → ℂ)
    (leftTrace rightTrace : ℝ → ℂ) : Prop :=
  WeakGradientOn (openCylinder lo hi) f gx gy ∧
    cylinderPeriodic f ∧ cylinderPeriodic gx ∧ cylinderPeriodic gy ∧
    MemLp f 2 (cylinderMeasure lo hi) ∧ MemLp gx 2 (cylinderMeasure lo hi) ∧
    MemLp gy 2 (cylinderMeasure lo hi) ∧
    MemLp leftTrace 2 circleMeasure ∧ MemLp rightTrace 2 circleMeasure ∧
    ∃ seq : ℕ → Plane → ℂ, smoothCylinderSequence seq ∧
      cylinderH1Converges lo hi seq f gx gy ∧
      cylinderTraceConverges lo seq leftTrace ∧ cylinderTraceConverges hi seq rightTrace

def cylinderGlue (c : ℝ) (minus plus : Plane → ℂ) (p : Plane) : ℂ :=
  if p.1 ≤ c then minus p else plus p

/-- Only standard local Sobolev completeness, trace continuity, and cancellation
of the matching interface traces. In the gluing clause the derivative fields
are the actual piecewise fields; no energy estimate or normalization changes.
This proposition intentionally has NO inhabitant. -/
def CylinderH1CompletionAndGluingTarget : Prop :=
  (∀ lo hi : ℝ, lo < hi → ∀ seq : ℕ → Plane → ℂ,
    smoothCylinderSequence seq → cylinderH1Cauchy lo hi seq →
    ∃ f gx gy : Plane → ℂ, ∃ leftTrace rightTrace : ℝ → ℂ,
      hasCylinderH1Traces lo hi f gx gy leftTrace rightTrace ∧
      cylinderH1Converges lo hi seq f gx gy ∧
      cylinderTraceConverges lo seq leftTrace ∧ cylinderTraceConverges hi seq rightTrace) ∧
  (∀ lo c hi : ℝ, lo < c → c < hi →
    ∀ fm gxm gym fp gxp gyp : Plane → ℂ, ∀ tmLeft tmRight tpLeft tpRight : ℝ → ℂ,
      hasCylinderH1Traces lo c fm gxm gym tmLeft tmRight →
      hasCylinderH1Traces c hi fp gxp gyp tpLeft tpRight →
      (tmRight =ᵐ[circleMeasure] tpLeft) →
      WeakGradientOn (openCylinder lo hi) (cylinderGlue c fm fp)
        (cylinderGlue c gxm gxp) (cylinderGlue c gym gyp))

end WP.V5.Stage1.FermiCollar.ClassicalTargets
