import Papers.WP.Proof.Probability.MonotoneProfile.Complete
import Papers.WP.Proof.Probability.LogScaleTransfer.Complete
import Papers.WP.Proof.Probability.PointMeasureDefinitions
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The source's general finite-mesh and logarithmic-volume transfer statements.
These concern genuine random continuous profiles and probability laws. They do not
assume or assert the missing WP/Brownian-plane convergence theorem. -/
noncomputable section
namespace WP.V5.Brownian
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal

/-- The finite-mesh component of v5:prop:bp-monotone-profile-upgrade. The topology
on C([0,∞),R) is the actual compact-open topology (uniform convergence on compacts). -/
theorem monotone_profile_law_upgrade {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {Ωlimit : Type*} [MeasurableSpace Ωlimit]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure Ωlimit) [IsProbabilityMeasure Q]
    (V : (n : ℕ) → Ω n → C(ℝ≥0, ℝ)) (Z : Ωlimit → C(ℝ≥0, ℝ))
    (hV : ∀ n, AEMeasurable (V n) (P n)) (hZ : AEMeasurable Z Q)
    (hmono : ∀ n, ∀ᵐ ω ∂P n, Monotone (V n ω))
    (hfinite : ∀ d : ℕ, ∀ times : Fin d → ℝ≥0,
      WP.Probability.LawConverges P (fun n ω i => V n ω (times i)) Q
        (fun ω i => Z ω (times i))) :
    WP.Probability.LawConverges P V Q Z := by
  exact monotone_profile_law_upgrade_proved P Q V Z hV hZ hmono hfinite

/-- The logarithmic-exponent component, allowing varying source probability spaces.
The source's area sample supplies X, and the limit at time one supplies positive Z. -/
theorem volume_log_exponent {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ωlimit : Type*} [MeasurableSpace Ωlimit]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure Ωlimit) [IsProbabilityMeasure Q]
    (X : (n : ℕ) → Ω n → ℝ) (Z : Ωlimit → ℝ)
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hZ : AEMeasurable Z Q)
    (hXpos : ∀ᶠ n in atTop, ∀ᵐ ω ∂P n, 0 < X n ω) (hZpos : ∀ᵐ ω ∂Q, 0 < Z ω)
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop atTop)
    (v : ℝ) (hv : 0 < v)
    (hnormalized : WP.Probability.LawConverges P
      (fun n ω => X n ω / (v * scale n ^ 4)) Q Z) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P n {ω |
        ε ≤ |Real.log (X n ω) / Real.log (scale n) - 4|}) atTop (𝓝 0) := by
  exact volume_log_exponent_proved P Q X Z hX hZ hXpos hZpos scale hscale v hv hnormalized

end WP.V5.Brownian
