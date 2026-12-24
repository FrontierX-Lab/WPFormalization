import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualOrderedGaugeReflection
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualCyclicFrameOverlap

/-! The original reflected frames agree by their original ray limits. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix Set PainleveBorel PainleveKapaevActual PainleveLowerActual
open PainleveInfinityActual PainleveSpectralConeActual PainleveVerticalActual
open scoped Topology ComplexConjugate

private lemma matrix_conj_conj (M : Mat2) : (M.map conj).map conj = M := by
  ext i j
  exact conj_conj _

private theorem reflected_lower_frame_eq_upper (k l : ℤ) {x : ℂ} (hx : conj x = x)
    (hReg : x ∈ actualKapaevRegularSet k) (hReg' : x ∈ actualKapaevRegularSet l)
    (hA : ∀ z : ℂ, (actualLaxA k (conj z) x).map conj = actualLaxA l z x) :
    (fun z => (actualLowerEntireMatrix k x (conj z)).map conj) = actualEntireMatrix l x := by
  let F := fun z => (actualLowerEntireMatrix k x (conj z)).map conj
  let G := actualEntireMatrix l x
  have hDeriv (z : ℂ) : HasDerivAt F (actualLaxA l z x * F z) z := by
    have h := hasDerivAt_pi.mp (actualLowerEntireMatrix_hasDerivAt k x (conj z))
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    have hij := hasDerivAt_conj_reflection (hasDerivAt_pi.mp (h i) j)
    have hMul : (actualLaxA k (conj z) x * actualLowerEntireMatrix k x (conj z)).map conj =
        actualLaxA l z x * F z := by
      rw [Matrix.map_mul (f := conj), hA]
    exact hij.congr_deriv (congrArg (fun M : Mat2 => M i j) hMul)
  have hDet (z : ℂ) : (F z).det = -1 := calc
    _ = conj (actualLowerEntireMatrix k x (conj z)).det := (RingHom.map_det (starRingEnd ℂ) _).symm
    _ = -1 := by rw [actualLowerEntireMatrix_det, map_neg, map_one]
  apply actualEntireFrames_eq_of_upper_principal_cone l x hDeriv
    (actualEntireMatrix_hasDerivAt l x) hDet
  intro φ hφ
  have hφ' : φ ∈ Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩
  have hF := actualLower_frame_reflection_normalized k hx hReg hφ
  have hG := (actual_spectral_identity_limits l hReg' hφ).1
  constructor
  · apply hF.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [liftedFrameNormalization, liftedSpectralGaugeInv_eq_branchGaugeInv hr hφ',
      liftedSpectralPhase_eq_infinityTheta x hr hφ']
  · apply hG.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [liftedFrameNormalization, liftedSpectralGaugeInv_eq_branchGaugeInv hr hφ',
      liftedSpectralPhase_eq_infinityTheta x hr hφ']
    rfl

/-- The reflected original upper and lower entire frames are the opposite actual partner frames. -/
theorem eventually_actualKapaevOrdered_entire_frame_reflection : ∀ᶠ a : ℝ in atTop,
    ∀ z : ℂ, let x := kapaevOrderedDeformation a
    (actualLowerEntireMatrix 0 x (conj z)).map conj = actualEntireMatrix (-1) x z ∧
      (actualEntireMatrix 0 x (conj z)).map conj = actualLowerEntireMatrix (-1) x z := by
  filter_upwards [eventually_actualKapaevOrdered_lax_conj,
    eventually_actualKapaevOrdered_regular] with a hLax hReg z
  let x := kapaevOrderedDeformation a
  have hx : conj x = x := by
    simp only [x, kapaevOrderedDeformation, map_neg, map_mul, map_pow, map_ofNat, conj_ofReal]
  have hA (w : ℂ) : (actualLaxA 0 (conj w) x).map conj = actualLaxA (-1) w x := (hLax w).1
  have hB (w : ℂ) : (actualLaxA (-1) (conj w) x).map conj = actualLaxA 0 w x := by
    have h := congrArg (fun M : Mat2 => M.map conj) (hA (conj w))
    simpa only [conj_conj, matrix_conj_conj] using h.symm
  have hLeft := reflected_lower_frame_eq_upper 0 (-1) hx hReg.1 hReg.2 hA
  have hRight := reflected_lower_frame_eq_upper (-1) 0 hx hReg.2 hReg.1 hB
  refine ⟨congrFun hLeft z, ?_⟩
  have h := congrArg (fun M : Mat2 => M.map conj) (congrFun hRight (conj z))
  simpa only [conj_conj, matrix_conj_conj] using h.symm

end WP.Analysis.PainleveKapaevSaddleActual
