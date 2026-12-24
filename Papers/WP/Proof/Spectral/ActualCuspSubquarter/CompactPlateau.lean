import Papers.WP.Proof.Spectral.CriticalMatching.Trials.QuotientCutoffPartition
import Papers.WP.Proof.Spectral.ActualQuotientPDE
import Mathlib.Topology.MetricSpace.Thickening

/-! A smooth plateau on a fixed compact part of the actual quotient, with
compact support in the prescribed open neighborhood. -/

noncomputable section
set_option autoImplicit false

open Filter Function Metric Set
open scoped ContDiff UpperHalfPlane MatrixGroups Topology
open WP.Geometry.HyperbolicModel WP.V5.Spectral.FilledWeightCocycle

namespace WP.V5.Task2.CriticalMoving.ActualOperator

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]

set_option maxHeartbeats 800000 in
-- A compact family of lifts gives a locally finite periodized cutoff.
/-- Every compact set inside an open part of the original quotient admits
a smooth plateau supported compactly inside that open part. -/
theorem exists_compact_quotient_smooth_plateau {K O : Set (OrbitSurface Γ)}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ χ : OrbitSurface Γ → ℝ, Continuous χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
      (∀ q, 0 ≤ χ q ∧ χ q ≤ 1) ∧ (∀ q ∈ K, χ q = 1) ∧
      ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ (fun q => (χ q : ℂ)))
        UpperHalfPlane.upperHalfPlaneSet := by
  classical
  let π := OrbitSurface.projection Γ
  let o := UpperHalfPlane.I
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (π o)
  let A : Set ℍ := closedBall o R ∩ π ⁻¹' K
  let A' : Set ℂ := ((↑) : ℍ → ℂ) '' A
  let W : Set ℂ := ((↑) : ℍ → ℂ) '' (ball o (R + 1) ∩ π ⁻¹' O)
  have hA : IsCompact A :=
    (isCompact_closedBall _ _).inter_right
      (hK.isClosed.preimage (OrbitSurface.continuous_projection Γ))
  have hA' : IsCompact A' := hA.image UpperHalfPlane.continuous_coe
  have hW : IsOpen W := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _
    (isOpen_ball.inter (hO.preimage (OrbitSurface.continuous_projection Γ)))
  have hAW : A' ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, ⟨closedBall_subset_ball (lt_add_one R) hz.1, hKO hz.2⟩, rfl⟩
  obtain ⟨δ, hδ, hδW⟩ := hA'.exists_cthickening_subset_open hW hAW
  have hAδ : A' ⊆ thickening δ A' := self_subset_thickening hδ _
  obtain ⟨φ, hφ, hφ01, hφS, hφOne⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_thickening hA'.isClosed hAδ
  have hSupp : tsupport φ ⊆ cthickening δ A' := by
    apply closure_minimal _ isClosed_cthickening
    rw [hφS]
    exact thickening_subset_cthickening _ _
  let L : Set ℍ := ((↑) : ℍ → ℂ) ⁻¹' cthickening δ A'
  have hL (z : ℍ) (hz : z ∈ L) : z ∈ ball o (R + 1) ∧ π z ∈ O := by
    obtain ⟨w, hw, he⟩ := hδW hz
    exact (UpperHalfPlane.coe_injective he) ▸ hw
  have hLC : IsCompact L := (isCompact_closedBall o (R + 1)).of_isClosed_subset
    (isClosed_cthickening.preimage UpperHalfPlane.continuous_coe)
    (fun z hz => ball_subset_closedBall (hL z hz).1)
  have hφBounds (z : ℍ) (hz : φ (z : ℂ) ≠ 0) : dist o z ≤ R + 1 :=
    calc
      dist o z = dist z o := dist_comm o z
      _ ≤ R + 1 := (mem_ball.mp (hL z (hSupp (subset_closure hz))).1).le
  let P := orbitPeriodized Γ φ
  have hPD (z : ℍ) : ContDiffAt ℝ ∞ P (z : ℂ) :=
    contDiffAt_orbitPeriodized Γ hφ hφBounds z
  have hPC : ContDiffOn ℝ ∞ P UpperHalfPlane.upperHalfPlaneSet := fun z hz =>
    (hPD ⟨z, hz⟩).contDiffWithinAt
  have hPQ (z w : ℍ) (hEq : π z = π w) : P (z : ℂ) = P (w : ℂ) := by
    obtain ⟨g, hg⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp hEq
    rw [← hg]
    exact (orbitPeriodized_smul Γ φ g z).symm
  let J (q : OrbitSurface Γ) : ℍ := (OrbitSurface.projection_surjective Γ q).choose
  have hJ (q : OrbitSurface Γ) : π (J q) = q :=
    (OrbitSurface.projection_surjective Γ q).choose_spec
  let χ (q : OrbitSurface Γ) := Real.smoothTransition (P (J q : ℂ))
  have hχ (z : ℍ) : χ (π z) = Real.smoothTransition (P (z : ℂ)) := by
    exact congrArg Real.smoothTransition (hPQ (J (π z)) z (hJ _))
  have hχC : Continuous χ := (OrbitSurface.continuous_iff Γ χ).mpr <|
    (Real.smoothTransition.continuous.comp (hPC.continuousOn.comp_continuous
      UpperHalfPlane.continuous_coe (fun z => z.im_pos))).congr (fun z => (hχ z).symm)
  have hSupport : support χ ⊆ π '' L := by
    intro q hq
    have hNz : P (J q : ℂ) ≠ 0 := fun he =>
      hq (by simp only [χ, he, Real.smoothTransition.zero_of_nonpos le_rfl])
    by_contra hOutside
    have hZero (g : Γ) : φ (mobiusComplex (g : SL(2, ℝ)) (J q : ℂ)) = 0 := by
      by_contra hφnz
      have hG : mobiusComplex (g : SL(2, ℝ)) (J q : ℂ) = ((g • J q : ℍ) : ℂ) := by
        rw [mobiusComplex, UpperHalfPlane.ofComplex_apply]
        rfl
      apply hOutside
      refine ⟨g • J q, hSupp (subset_closure (hG ▸ hφnz)), ?_⟩
      exact (OrbitSurface.projection_smul Γ g (J q)).trans (hJ q)
    exact hNz (by simp only [P, orbitPeriodized, hZero, tsum_zero])
  have hCompact : IsCompact (π '' L) := hLC.image (OrbitSurface.continuous_projection Γ)
  have hTs : tsupport χ ⊆ π '' L := closure_minimal hSupport hCompact.isClosed
  have hχ1 (q : OrbitSurface Γ) (hq : q ∈ K) : χ q = 1 := by
    have hq' : q ∈ π '' closedBall o R := by
      rw [OrbitSurface.image_closedBall_projection]
      exact hR hq
    obtain ⟨z, hz, rfl⟩ := hq'
    have hzA : (z : ℂ) ∈ A' := ⟨z, ⟨hz, hq⟩, rfl⟩
    have hφ1 := (hφOne _).mp hzA
    obtain ⟨S,hS⟩ := orbitPeriodized_eventually_finite Γ φ hφBounds z
    have hSum : Summable (fun g : Γ => φ (mobiusComplex (g : SL(2, ℝ)) (z : ℂ))) :=
      summable_of_hasFiniteSupport (S.finite_toSet.subset (fun g hg => by
        by_contra h
        exact hg (hS.self_of_nhds g h)))
    have hP : 1 ≤ P (z : ℂ) := by
      calc
        1 = φ (mobiusComplex ((1 : Γ) : SL(2, ℝ)) (z : ℂ)) := by
          rw [Subgroup.coe_one, mobiusComplex, UpperHalfPlane.ofComplex_apply]
          simpa using hφ1.symm
        _ ≤ P (z : ℂ) := hSum.le_tsum 1 (fun g _ => (hφ01 (mem_range_self _)).1)
    rw [hχ, Real.smoothTransition.one_of_one_le hP]
  have hLift :
      ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ (fun q => (χ q : ℂ)))
        UpperHalfPlane.upperHalfPlaneSet := by
    have hSmooth : ContDiffOn ℝ ∞ (fun z => ((Real.smoothTransition (P z) : ℝ) : ℂ))
        UpperHalfPlane.upperHalfPlaneSet :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        (Real.smoothTransition.contDiff.comp_contDiffOn hPC)
    apply hSmooth.congr
    intro z hz
    let w : ℍ := ⟨z, hz⟩
    change ActualPDE.zeroExtendedLift Γ (fun q => (χ q : ℂ)) (w : ℂ) =
      (Real.smoothTransition (P (w : ℂ)) : ℝ)
    rw [ActualPDE.zeroExtendedLift, dite_eq_left (show 0 < (w : ℂ).im from w.im_pos)]
    exact congrArg Complex.ofReal (hχ w)
  exact ⟨χ, hχC, hCompact.of_isClosed_subset (isClosed_tsupport χ) hTs,
    hTs.trans (by rintro _ ⟨z, hz, rfl⟩; exact (hL z hz).2),
    fun q => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, hχ1, hLift⟩

end WP.V5.Task2.CriticalMoving.ActualOperator
