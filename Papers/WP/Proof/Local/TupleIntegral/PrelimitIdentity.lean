import Papers.WP.Proof.Local.TupleIntegral.SamplingCap
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! The actual prelimit identity, appT `rev:eq-prelimit-factorial`.
The proof uses fixed counting/configuration kernels, ordinary Giry/Fubini
integration, and the proved geometric uniform cap. There is no tuple identity
or integrability assumption in the classical source specification. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
namespace WP.V5.Local.TupleIntegral
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Factorial.InversionProof

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} Ppsi}
  {H : HyperbolicCurveGeometry.{0,v,w} G}
  {A : AmbientRealization H} {hcomplete : CompleteAmbient A}

theorem stronglyMeasurable_factorialIntegral (j : ℕ)
    (f : (Fin j → PSL2) → ℝ) (hf : Measurable f) :
    StronglyMeasurable (fun q : Configuration PSL2 => ∫ a, f a ∂orderedFactorialMeasure q j) := by
  let K : ProbabilityTheory.Kernel (Configuration PSL2) (Fin j → PSL2) :=
    ⟨fun q => orderedFactorialMeasure q j, ExpectedProof.measurable_orderedFactorialMeasure j⟩
  exact hf.stronglyMeasurable.integral_kernel (κ := K)

/-- On the SAME actual quotient, normalized rooting produces precisely the
physical frame integral of the ordered distinct primitive tuples. -/
theorem surface_factorialIntegral (B : SourceBundle A hcomplete)
    (S : PrimitiveSamplingMeasurability B) (Gamma : CofiniteSurfaceGroup)
    (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ) (hf : Measurable f) :
    (∫ q, (∫ a, f a ∂orderedFactorialMeasure q j) ∂surfaceConfigurationLaw Gamma R) =
      ((area Gamma.val univ)⁻¹).toReal *
        ∫ fr : FrameBundle Gamma.val,
          ∑ t : OrderedTuple (frameConfiguration Gamma.val R fr).atoms j,
            f (fun i => (t.val i).val) ∂frameMeasure Gamma.val := by
  classical
  rw [surfaceConfigurationLaw,
    integral_map_of_stronglyMeasurable (S.frame Gamma.val R)
      (stronglyMeasurable_factorialIntegral j f hf), normalizedFrameMeasure,
    integral_smul_measure, smul_eq_mul]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun fr => InversionProof.integral_orderedFactorialMeasure _ j f

/-- Exact annealed factorial identity for actual source groups. The ordinary
classical W parameter identifies this original G.wpMeasure with the WP
orbifold measure, excluding arbitrary reweighting of the weak G interface.
No carrier decomposition, correlation bound or limit is assumed or proved. -/
theorem prelimit_factorial_identity (B : SourceBundle A hcomplete)
    (_W : ClassicalWPSource B) (S : PrimitiveSamplingMeasurability B)
    (g n : ℕ) (hs : WP.Stable g n) (R : ℝ) (hR : 0 ≤ R)
    (hpos : G.wpMeasure g n (fun _ => 0) univ ≠ 0) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ a, ‖f a‖ ≤ C) :
    (∫ a, f a ∂prelimitFactorialMeasure B g n hs R j) =
      ∫ X : G.Moduli g n (fun _ => 0),
        ((area (B.group g n hs X) univ)⁻¹).toReal *
          ∫ fr : FrameBundle (B.group g n hs X),
            ∑ t : OrderedTuple (frameConfiguration (B.group g n hs X) R fr).atoms j,
              f (fun i => (t.val i).val) ∂frameMeasure (B.group g n hs X)
        ∂wpProbability G g n := by
  have hIf := integrable_prelimitFactorialMeasure B S g n hs R hR hpos j f hf C hC
  have hInner := InversionProof.integrable_integral_bind (wpConfigurationLaw B g n hs R)
    (fun q => orderedFactorialMeasure q j)
    (ExpectedProof.measurable_orderedFactorialMeasure j) f hIf
  rw [prelimitFactorialMeasure, expectedFactorialMeasure,
    InversionProof.integral_bind _ _ (ExpectedProof.measurable_orderedFactorialMeasure j) _ hIf,
    wpConfigurationLaw,
    InversionProof.integral_bind _ _ (S.family g n hs R) _ hInner]
  apply integral_congr_ae
  exact ae_of_all _ fun X => surface_factorialIntegral B S _ R j f hf

/-- The physical Gauss--Bonnet area is a derived equality, rather than a
topological definition substituted for the actual measure. -/
theorem prelimit_factorial_identity_area (B : SourceBundle A hcomplete)
    (W : ClassicalWPSource B) (S : PrimitiveSamplingMeasurability B)
    (g n : ℕ) (hs : WP.Stable g n) (R : ℝ) (hR : 0 ≤ R)
    (hpos : G.wpMeasure g n (fun _ => 0) univ ≠ 0) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ a, ‖f a‖ ≤ C) :
    (∫ a, f a ∂prelimitFactorialMeasure B g n hs R j) =
      (2 * Real.pi * (2 * (g : ℝ) - 2 + (n : ℝ)))⁻¹ *
        ∫ X : G.Moduli g n (fun _ => 0),
          ∫ fr : FrameBundle (B.group g n hs X),
            ∑ t : OrderedTuple (frameConfiguration (B.group g n hs X) R fr).atoms j,
              f (fun i => (t.val i).val) ∂frameMeasure (B.group g n hs X)
          ∂wpProbability G g n := by
  rw [prelimit_factorial_identity B W S g n hs R hR hpos j f hf C hC]
  have hp : 0 ≤ 2 * Real.pi * (2 * (g : ℝ) - 2 + (n : ℝ)) := by
    have hr : (2 : ℝ) < 2 * (g : ℝ) + (n : ℝ) := by exact_mod_cast hs
    exact le_of_lt (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith))
  simp_rw [B.actualArea, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp]
  exact integral_const_mul _ _

end WP.V5.Local.TupleIntegral
