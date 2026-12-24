import Papers.WP.Proof.RandomGeometry.V5BCNative.RootNormalizer.DominatingBounds

/-! The v5 native q-integral step is an OWN dominated-convergence proof.
Only the generic independent fixed-K local theorem is deferred upstream;
no q/normalizer/RN/TV conclusion is a Source field. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.RootNormalizer
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor ChildLaw RootEnvelope
open WP.V5.Brownian.BC.Convolution

theorem native_root_ratio_limit [IsProbabilityMeasure ordinaryChildLaw]
    (hm : rootFiveHalvesMoment ≠ ∞) (c : ℝ) (hc : 0<c)
    (hReg : Tendsto (fun n : ℕ => (ordinaryLeafMass n).toReal / (n:ℝ)^(-((3:ℝ)/2))) atTop (𝓝 c))
    (C : ℝ) (hC : 0≤C)
    (hF : ∀ k, 0<k → ordinaryLeafMass k ≤ ENNReal.ofReal (C*(k:ℝ)^(-((3:ℝ)/2)))) :
    Tendsto (fun n : ℕ => (rootNormalizer n).toReal / (ordinaryLeafMass n).toReal)
      atTop (𝓝 expectedChildren.toReal) := by
  obtain ⟨A,hA,hBound⟩ := exists_eventual_rootRatio_domination c hc hReg C hC hF
  have hInt : Integrable (fun d : RootDecoration => A*rootPower d) rootDecorationQ :=
    (integrable_rootPower hm).const_mul A
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (fun d : RootDecoration => A*rootPower d)
    (Eventually.of_forall (fun n : ℕ => (measurable_rootRatio n).aestronglyMeasurable))
    (hBound.mono (fun n hn => Eventually.of_forall hn)) hInt
    (Eventually.of_forall (fun d : RootDecoration => rootRatio_pointwise c hc hReg d))
  rw [integral_rootDegreeReal] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact integral_rootRatio_eq n hn

theorem native_root_normalizer_asymptotic [IsProbabilityMeasure ordinaryChildLaw]
    (ht : biasedRootPatchMeasure univ ≠ ∞) (hm : rootFiveHalvesMoment ≠ ∞)
    (c : ℝ) (hc : 0<c)
    (hReg : Tendsto (fun n : ℕ => (ordinaryLeafMass n).toReal / (n:ℝ)^(-((3:ℝ)/2))) atTop (𝓝 c))
    (C : ℝ) (hC : 0≤C)
    (hF : ∀ k, 0<k → ordinaryLeafMass k ≤ ENNReal.ofReal (C*(k:ℝ)^(-((3:ℝ)/2)))) :
    Tendsto (fun n : ℕ => (rootNormalizer n).toReal /
      (expectedChildren.toReal * (ordinaryLeafMass n).toReal)) atTop (𝓝 (1:ℝ)) := by
  have hE := ENNReal.toReal_pos (ne_of_gt (NativeQ.expectedChildren_pos_of_finite ht))
    (expectedChildren_ne_top_of_fivehalves hm)
  have h := (native_root_ratio_limit hm c hc hReg C hC hF).div_const expectedChildren.toReal
  rw [div_self hE.ne'] at h
  apply h.congr'
  exact Eventually.of_forall (fun n : ℕ => by dsimp only; rw [div_div,mul_comm])

theorem native_root_normalizer_from_total_tail [IsProbabilityMeasure ordinaryChildLaw]
    (ht : biasedRootPatchMeasure univ ≠ ∞) (hm : rootFiveHalvesMoment ≠ ∞)
    (c : ℝ) (hc : 0<c)
    (hReg : Tendsto (fun n : ℕ => (ordinaryLeafMass n).toReal / (n:ℝ)^(-((3:ℝ)/2))) atTop (𝓝 c))
    (C : ℝ) (hC : 0≤C)
    (hTotal : ∀ r : ℕ, 0<r →
      (criticalTreeMeasure (Real.pi/2)).real {t | t.1.numLeaves+1=r} ≤ C*(r:ℝ)^(-((3:ℝ)/2))) :
    Tendsto (fun n : ℕ => (rootNormalizer n).toReal /
      (expectedChildren.toReal * (ordinaryLeafMass n).toReal)) atTop (𝓝 (1:ℝ)) :=
  native_root_normalizer_asymptotic ht hm c hc hReg C hC (nonroot_tail_of_total_tail C hC hTotal)

end WP.V5.Brownian.BC.RootNormalizer
