import Papers.WP.Proof.Spectral.Huang.ActualDistribution.FiniteJet

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.ActualDistribution
open WP WP.External CriticalMeanSource CriticalMeanProof CriticalCountProof
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving MeasureTheory Set TopologicalSpace
open scoped Distributions

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (D : ClassicalBorderedWPSource W A.bordered) (b : HuangBump)
  (E : ActualWeightedExtension G H A b)
include G H A B W D

lemma actual_extension_test_vanishes (n : ℕ) (hn : 1 ≤ n) (phi : RealTest)
    (hs : tsupport phi ⊆ (Icc 0 (huangMultiplierA b))ᶜ) : E.functional n phi = 0 := by
  have hj : JetBound (2*E.exponent+2) (huangMultiplierA b) phi 0 := by
    refine ⟨le_rfl, ?_⟩
    intro j _hj x hx
    have hnots : x ∉ tsupport phi := fun h => hs h hx
    have hnF : x ∉ tsupport (iteratedFDeriv ℝ j (phi : ℝ → ℝ)) :=
      fun h => hnots (tsupport_iteratedFDeriv_subset j h)
    have hz := image_eq_zero_of_notMem_tsupport hnF
    simp only [iteratedDeriv_eq_iteratedFDeriv, hz, zero_apply,
      abs_zero, le_refl]
  have h := ActualResponse.actual_extension_jet_bound G H A B W D b E n hn phi phi.contDiff 0 hj
  have hz : |E.functional n phi| ≤ 0 := by simpa only [mul_zero] using h
  exact abs_nonpos_iff.mp hz

/-- The genuine distribution retains the full CLOSED source multiplier
support, so later Cauchy jump arguments include possible endpoint atoms and
their derivatives rather than silently discarding them. -/
theorem actual_fixed_n_compact_distribution_exists (n : ℕ) (hn : 1 ≤ n) :
    ∃ T : Distribution (⊤ : Opens ℝ) ℝ ⊤,
      (∀ phi : RealTest, T phi = E.functional n phi) ∧
      Distribution.dsupport (fun phi : RealTest => T phi) ⊆ Icc 0 (huangMultiplierA b) := by
  obtain ⟨T, hT⟩ := actual_fixed_n_distribution_exists G H A B W D b E n hn
  refine ⟨T, hT, ?_⟩
  have hv : Distribution.IsVanishingOn (fun phi : RealTest => T phi) (Icc 0 (huangMultiplierA b))ᶜ := by
    intro phi hphi
    change T phi = 0
    rw [hT]
    exact actual_extension_test_vanishes G H A B W D b E n hn phi hphi
  intro x hx
  exact (Distribution.mem_dsupport_iff x).mp hx (Icc 0 (huangMultiplierA b)) hv isClosed_Icc

/-- The ACTUAL weighted second difference is a complex Mathlib compact
Distribution, not a free measure or a Cauchy-transform result field. -/
theorem actual_weighted_second_compact_distribution_exists :
    ∃ T : ComplexDistribution,
      (∀ phi : RealTest, T phi = ((E.functional 3 phi-2*E.functional 2 phi+E.functional 1 phi : ℝ) : ℂ)) ∧
      Distribution.dsupport (fun phi : RealTest => T phi) ⊆ Icc 0 (huangMultiplierA b) ∧
      IsCompact (Distribution.dsupport (fun phi : RealTest => T phi)) := by
  obtain ⟨T1, hT1, _hs1⟩ := actual_fixed_n_compact_distribution_exists G H A B W D b E 1 le_rfl
  obtain ⟨T2, hT2, _hs2⟩ := actual_fixed_n_compact_distribution_exists G H A B W D b E 2 (by decide)
  obtain ⟨T3, hT3, _hs3⟩ := actual_fixed_n_compact_distribution_exists G H A B W D b E 3 (by decide)
  let T : ComplexDistribution := Distribution.mapCLM Complex.ofRealCLM (T3-(2 : ℝ)•T2+T1)
  have hT (phi : RealTest) : T phi = ((E.functional 3 phi-2*E.functional 2 phi+E.functional 1 phi : ℝ) : ℂ) := by
    change ((T3 phi-2*T2 phi+T1 phi : ℝ) : ℂ) = _
    rw [hT3, hT2, hT1]
  have hs : Distribution.dsupport (fun phi : RealTest => T phi) ⊆ Icc 0 (huangMultiplierA b) := by
    have hv : Distribution.IsVanishingOn (fun phi : RealTest => T phi) (Icc 0 (huangMultiplierA b))ᶜ := by
      intro phi hphi
      change T phi = 0
      rw [hT, actual_extension_test_vanishes G H A B W D b E 3 (by decide) phi hphi,
        actual_extension_test_vanishes G H A B W D b E 2 (by decide) phi hphi,
        actual_extension_test_vanishes G H A B W D b E 1 le_rfl phi hphi]
      norm_num
    intro x hx
    exact (Distribution.mem_dsupport_iff x).mp hx (Icc 0 (huangMultiplierA b)) hv isClosed_Icc
  exact ⟨T, hT, hs, isCompact_Icc.of_isClosed_subset Distribution.isClosed_dsupport hs⟩

end WP.V5.Spectral.ActualDistribution
