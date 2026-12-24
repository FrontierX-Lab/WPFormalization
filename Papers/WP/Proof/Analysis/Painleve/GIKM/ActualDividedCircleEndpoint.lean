import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedAngularSectors
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedEndpointGrowth
import Papers.WP.Proof.Analysis.Painleve.GIKM.PhysicalCircleCauchyEndpoint

/-! Analytic adjacent traces at all four actual matching-circle junctions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open AddCircle Complex Filter Matrix Metric Set ActualAiry PainleveCauchyActual
open PainleveKapaevActual
open scoped Topology Matrix.Norms.Elementwise

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private theorem exists_analytic_airyCone_divided_branch {a : ℝ} {x p : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (hp : p + 2 * (a : ℂ) ≠ 0) (k : Fin 4) :
    ∃ B : ℂ → Mat2, AnalyticAt ℂ B p ∧ ∀ z : ℂ, z + 2 * (a : ℂ) ∈ airyCone k →
      B z = actualDividedSaddleBranch a x
        (kapaevDeformedFrameIndex (spectralSector_of_airyCone k)) z := by
  let m := kapaevDeformedFrameIndex (spectralSector_of_airyCone k)
  by_cases hSlit : p + 2 * (a : ℂ) ∈ slitPlane
  · exact ⟨actualDividedSaddleBranch a x m, actualDividedSaddleBranch_analyticAt hx m hSlit,
      fun _ _ => rfl⟩
  have hRe : (p + 2 * (a : ℂ)).re ≤ 0 := le_of_not_gt fun h => hSlit (Or.inl h)
  have hIm : (p + 2 * (a : ℂ)).im = 0 := not_ne_iff.mp fun h => hSlit (Or.inr h)
  have hRe' : (p + 2 * (a : ℂ)).re < 0 := lt_of_le_of_ne hRe fun he =>
    hp (Complex.ext (he.trans zero_re.symm) (hIm.trans zero_im.symm))
  have hLeft : p.re < -2 * a := by
    norm_num [add_re, mul_re] at hRe'
    linarith
  let upper : Bool := decide (2 ≤ k.val)
  obtain ⟨B, hB, hEq⟩ := exists_analytic_actualDividedSaddleBranch_on_cut hx hLeft m upper
  refine ⟨B, hB, fun z hz => hEq z ?_⟩
  have hShift : (z + 2 * (a : ℂ)).im = z.im := by simp [add_im, mul_im]
  fin_cases k
  · change z.im < 0
    rw [← hShift]
    exact hz.1
  · change z.im < 0
    rw [← hShift]
    exact hz.1
  · change 0 < z.im
    rw [← hShift]
    exact hz.1
  · change 0 < z.im
    rw [← hShift]
    exact hz.1

private theorem actual_circle_branch_density {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 x = 1) {p : ℂ}
    (hp : ‖p + 2 * (a : ℂ)‖ = a * ρ) (k : Fin 4) (i j : Fin 2) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A p ∧ ∀ t : AddCircle (1 : ℝ),
      kapaevMatchingCircleDisplacement (a * ρ) t ∈ airyCone k →
      actualDividedCircleAdditiveJump a ρ x i j t = A (kapaevMatchingCircle a (a * ρ) t) := by
  have hR := mul_pos h.positiveScale h.positiveRadius
  have hSize : a * ρ < 5 * a := by
    have hSmall := mul_le_mul_of_nonneg_left h.radiusLeOne h.positiveScale.le
    rw [mul_one] at hSmall
    linarith [h.positiveScale]
  have hN : p + 2 * (a : ℂ) ≠ 0 := by
    intro he
    rw [he, norm_zero] at hp
    exact hR.ne' hp.symm
  obtain ⟨B, hB, hEq⟩ := exists_analytic_airyCone_divided_branch hx hN k
  let M (z : ℂ) := actualDividedAiryBranch a x 0 z - B z
  have hA : AnalyticAt ℂ M p :=
    (actualDividedAiryBranch_analyticAt h.positiveScale hx 0 (hp.trans_lt hSize)).sub hB
  refine ⟨fun z => M z i j, analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hA i) j, ?_⟩
  intro t ht
  let z := kapaevMatchingCircle a (a * ρ) t
  have hZ : z + 2 * (a : ℂ) ∈ airyCone k := by rwa [matchingCircle_shift]
  have hSlit : z + 2 * (a : ℂ) ∈ slitPlane := by
    apply Or.inr
    fin_cases k
    · exact hZ.1.ne
    · exact hZ.1.ne
    · exact hZ.1.ne'
    · exact hZ.1.ne'
  have hZsize : ‖z + 2 * (a : ℂ)‖ < 5 * a := by
    rw [matchingCircle_shift, norm_kapaevMatchingCircleDisplacement hR.le]
    exact hSize
  have hMatch := actualDividedCircle_outer_eq_inner_mul h.positiveScale hx hZero hSlit
    hZsize k hZ
  change _ = (actualDividedAiryBranch a x 0 z - B z) i j
  rw [hEq z hZ, hMatch, ← mul_one_sub]
  simp only [actualDividedCircleAdditiveJump, z, matchingCircle_shift]

/-- The literal full matching-circle integral has sub-pole growth at every
point on the circle, including each of the four original junctions. -/
theorem tendsto_mul_actualDividedCircleCauchy_at_point {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x p : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 x = 1) (hp : p ∈ sphere (-2 * (a : ℂ)) (a * ρ))
    (i j : Fin 2) :
    Tendsto (fun z : ℂ => (z - p) * actualDividedCircleCauchy a ρ x i j z)
      (𝓝[actualDividedOffSupport a ρ] p) (𝓝 0) := by
  let φ := physicalCircleArc (-2 * (a : ℂ)) (a * ρ)
  obtain ⟨q, hq, l, r, hNear⟩ := exists_actualDividedAdjacentAngularSectors h hp
  change φ (q : ℂ) = p at hq
  have hp' : ‖p + 2 * (a : ℂ)‖ = a * ρ := by
    rw [mem_sphere, dist_eq_norm,
      show p - (-2 * (a : ℂ)) = p + 2 * (a : ℂ) by ring] at hp
    exact hp
  obtain ⟨A, hA, hEqA⟩ := actual_circle_branch_density h hx hZero hp' l i j
  obtain ⟨B, hB, hEqB⟩ := actual_circle_branch_density h hx hZero hp' r i j
  have hTrace : ∀ᶠ t : ℝ in 𝓝 q, (t < q → actualDividedCircleAdditiveJump a ρ x i j
      (t : AddCircle (1 : ℝ)) = A (φ (t : ℂ))) ∧
      (q < t → actualDividedCircleAdditiveJump a ρ x i j
      (t : AddCircle (1 : ℝ)) = B (φ (t : ℂ))) := by
    filter_upwards [hNear] with t ht
    change (_ → φ (t : ℂ) + 2 * (a : ℂ) ∈ airyCone l) ∧
      (_ → φ (t : ℂ) + 2 * (a : ℂ) ∈ airyCone r) at ht
    have htArc : φ (t : ℂ) = kapaevMatchingCircle a (a * ρ) (t : AddCircle (1 : ℝ)) :=
      physicalCircleArc_real _ _ t
    rw [htArc]
    exact ⟨fun hT => hEqA _ (by simpa only [htArc, matchingCircle_shift] using ht.1 hT),
      fun hT => hEqB _ (by simpa only [htArc, matchingCircle_shift] using ht.2 hT)⟩
  have hA' : AnalyticAt ℂ A (φ (q : ℂ)) := by rwa [hq]
  have hB' : AnalyticAt ℂ B (φ (q : ℂ)) := by rwa [hq]
  have ht := tendsto_mul_physicalCircleCauchy_at_piecewise_analytic_point
    (mul_pos h.positiveScale h.positiveRadius) q
    (integrable_actualDividedCircleAdditiveJump h hx i j) hA' hB' hTrace
  dsimp only at ht
  change Tendsto (fun z : ℂ => (z - φ (q : ℂ)) * actualDividedCircleCauchy a ρ x i j z)
      (𝓝[(sphere (-2 * (a : ℂ)) (a * ρ))ᶜ] (φ (q : ℂ))) (𝓝 0) at ht
  rw [hq] at ht
  exact ht.mono_left (nhdsWithin_mono _ fun _ hz => fun hC => hz (Or.inr hC))

/-- All five original finite junctions in the reconstructed divided correction
are removable, using the first identity Stokes jump. -/
theorem exists_entire_actualDividedCauchyRemainder_of_first_identity_jump {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 x = 1) (i j : Fin 2) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      EqOn F (fun z => actualKapaevDeformedCorrection a ρ x z i j -
        actualDividedCauchySum a ρ x i j z) (actualDividedOffSupport a ρ) :=
  exists_entire_actualDividedCauchyRemainder_of_circle_junctions h hx hZero i j fun _ _ hp =>
    tendsto_mul_actualDividedCircleCauchy_at_point h hx hZero hp i j

end WP.Analysis.PainleveKapaevSaddleActual
