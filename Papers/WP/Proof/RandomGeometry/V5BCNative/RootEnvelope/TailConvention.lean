import Papers.WP.Proof.RandomGeometry.V5BCNative.RootEnvelope.NormalizerBound

/-! Exact total-leaf versus nonroot-leaf tail convention. The independently
classical input here is a bound on the FIXED actual pi/2 law, with total
leaves r. The project proof converts it to f_m at NONROOT size m, using the
already proved finite actual size masses, not a silent index shift. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.RootEnvelope
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor ChildLaw

theorem nonroot_tail_of_total_tail (C : ℝ) (hC : 0 ≤ C)
    (hTotal : ∀ r : ℕ, 0 < r →
      (criticalTreeMeasure (Real.pi/2)).real {t | t.1.numLeaves+1=r} ≤
        C*(r:ℝ)^(-((3:ℝ)/2))) :
    ∀ m : ℕ, 0 < m → ordinaryLeafMass m ≤ ENNReal.ofReal (C*(m:ℝ)^(-((3:ℝ)/2))) := by
  intro m hm
  have h := hTotal (m+1) (by omega)
  have he : {t : FiniteTree | t.1.numLeaves+1=m+1} = {t : FiniteTree | t.1.numLeaves=m} := by
    ext t
    simp
  rw [he] at h
  have hR : (ordinaryLeafMass m).toReal ≤ C*((m+1:ℕ):ℝ)^(-((3:ℝ)/2)) := by
    simpa only [measureReal_def,ordinaryLeafMass,ordinaryChildLaw] using h
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hr := Real.rpow_le_rpow_of_nonpos hmR
    (show (m:ℝ) ≤ ((m+1:ℕ):ℝ) by exact_mod_cast Nat.le_succ m)
    (by norm_num : -((3:ℝ)/2) ≤ 0)
  calc
    ordinaryLeafMass m = ENNReal.ofReal ((ordinaryLeafMass m).toReal) :=
      (ENNReal.ofReal_toReal (ordinaryLeafMass_ne_top m)).symm
    _ ≤ ENNReal.ofReal (C*((m+1:ℕ):ℝ)^(-((3:ℝ)/2))) := ENNReal.ofReal_le_ofReal hR
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hr hC)

theorem rootNormalizer_power_bound_from_total_tail [IsProbabilityMeasure ordinaryChildLaw]
    (n : ℕ) (hn : 2 ≤ n) (C : ℝ) (hC : 0 ≤ C)
    (hTotal : ∀ r : ℕ, 0 < r →
      (criticalTreeMeasure (Real.pi/2)).real {t | t.1.numLeaves+1=r} ≤
        C*(r:ℝ)^(-((3:ℝ)/2))) :
    rootNormalizer n ≤ ENNReal.ofReal
      (C*(2:ℝ)^((3:ℝ)/2)*(n:ℝ)^(-((3:ℝ)/2))) * rootFiveHalvesMoment :=
  rootNormalizer_le_power_moment n hn C hC (nonroot_tail_of_total_tail C hC hTotal)

end WP.V5.Brownian.BC.RootEnvelope
