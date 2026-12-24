import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevDeformedSpectralSectors

/-! The actual entire frames on both banks of the physical saddle and real segments. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Set PainleveKapaevActual PainleveInfinityActual
open scoped Topology Matrix.Norms.Elementwise

private lemma tendsto_actualDeformedFrame_of_eventual_sector {a : ℝ} (ha : 0 < a) {x z : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) {p : ℝ → ℂ}
    (hp : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 z)) (j : Fin 5)
    (hj : ∀ᶠ e : ℝ in 𝓝[>] 0, p e ∈ kapaevDeformedSpectralSector a j) :
    Tendsto (fun e : ℝ => actualDeformedSpectralFrame a x (p e)) (𝓝[>] 0)
      (𝓝 (actualCyclicUpperFrame (kapaevDeformedFrameIndex j) x z)) := by
  let i := kapaevDeformedFrameIndex j
  have h := (actualCyclicUpperFrame_hasDerivAt i hx z).continuousAt.tendsto.comp hp
  apply h.congr'
  filter_upwards [hj] with e he
  exact (actualDeformedSpectralFrame_eq ha x he).symm

private lemma tendsto_spectralRay_offset (z d : ℂ) :
    Tendsto (fun e : ℝ => z + (e : ℂ) * d) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
  have h : ContinuousAt (fun e : ℝ => z + (e : ℂ) * d) 0 := by fun_prop
  simpa only [ofReal_zero, zero_mul, add_zero] using h.tendsto.mono_left nhdsWithin_le_nhds

theorem actualDeformedSpectralFrame_saddle_right_trace {a : ℝ} (ha : 0 < a) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (q : ℝ) :
    Tendsto (fun e : ℝ => actualDeformedSpectralFrame a x (saddleContour a q + (e : ℂ)))
      (𝓝[>] 0) (𝓝 (actualCyclicUpperFrame 0 x (saddleContour a q))) := by
  have hp : Tendsto (fun e : ℝ => saddleContour a q + (e : ℂ)) (𝓝[>] (0 : ℝ))
      (𝓝 (saddleContour a q)) := by simpa only [mul_one] using tendsto_spectralRay_offset (saddleContour a q) 1
  apply tendsto_actualDeformedFrame_of_eventual_sector ha hx hp 0
  filter_upwards [self_mem_nhdsWithin] with e he
  exact saddlePlusSide_horizontal ha q he

private lemma saddle_left_mem_sectors {a : ℝ} (ha : 0 < a) (q : ℝ) {e : ℝ}
    (he : e ∈ Ioo 0 a) :
    let p := saddleContour a q - (e : ℂ)
    (q < 0 → p ∈ kapaevDeformedSpectralSector a 1) ∧
    (0 < q → p ∈ kapaevDeformedSpectralSector a 4) := by
  let p := saddleContour a q - (e : ℂ)
  have hSide : p ∈ saddleMinusSide a := saddleMinusSide_horizontal ha q he.1
  have hRe : 0 < p.re + 2 * a := by
    dsimp only [p]
    rw [sub_re, ofReal_re]
    linarith only [saddleContour_re_lower ha q, he.2, ha]
  have hIm : p.im = (saddleContour a q).im := by simp [p]
  have hUp (hq : q < 0) : 0 < p.im := by
    have hm := (saddleContour_downward ha (neg_pos.mpr hq)).2
    simpa only [hIm, neg_neg] using hm
  have hDown (hq : 0 < q) : p.im < 0 := by
    rw [hIm]
    exact (saddleContour_downward ha hq).1
  constructor
  · intro hq
    have hPos := hUp hq
    exact ⟨hSide, hPos, add_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hRe) hPos⟩
  · intro hq
    have hNeg := hDown hq
    exact ⟨hSide, hNeg, sub_pos.mpr (hNeg.trans (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hRe))⟩

theorem actualDeformedSpectralFrame_saddle_left_trace {a : ℝ} (ha : 0 < a) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) {q : ℝ} (hq : q ≠ 0) :
    Tendsto (fun e : ℝ => actualDeformedSpectralFrame a x (saddleContour a q - (e : ℂ)))
      (𝓝[>] 0) (𝓝 (actualCyclicUpperFrame (if q < 0 then -1 else 2) x (saddleContour a q))) := by
  let p (e : ℝ) := saddleContour a q - (e : ℂ)
  have hp : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 (saddleContour a q)) := by
    simpa only [p, mul_neg_one, sub_eq_add_neg] using tendsto_spectralRay_offset (saddleContour a q) (-1)
  rcases lt_or_gt_of_ne hq with hn | hP
  · rw [ite_eq_left hn]
    apply tendsto_actualDeformedFrame_of_eventual_sector ha hx hp 1
    filter_upwards [Ioo_mem_nhdsGT ha] with e he
    exact (saddle_left_mem_sectors ha q he).1 hn
  · rw [ite_eq_right hP.not_gt]
    apply tendsto_actualDeformedFrame_of_eventual_sector ha hx hp 4
    filter_upwards [Ioo_mem_nhdsGT ha] with e he
    exact (saddle_left_mem_sectors ha q he).2 hP

/-- The literal original upper Stokes factor takes the west saddle bank to the east bank. -/
theorem actualDeformedSpectralFrame_saddle_jump {a : ℝ} (ha : 0 < a) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1)
    {q : ℝ} (hq : q ≠ 0) :
    ∃ rightFrame leftFrame : Mat2,
      Tendsto (fun e : ℝ => actualDeformedSpectralFrame a x (saddleContour a q + (e : ℂ))) (𝓝[>] 0) (𝓝 rightFrame) ∧
      Tendsto (fun e : ℝ => actualDeformedSpectralFrame a x (saddleContour a q - (e : ℂ))) (𝓝[>] 0) (𝓝 leftFrame) ∧
      rightFrame = leftFrame * upperStokes (if q < 0 then actualPhysicalSaddleMultiplier x - I
        else actualPhysicalSaddleMultiplier x) := by
  refine ⟨_, _, actualDeformedSpectralFrame_saddle_right_trace ha hx q,
    actualDeformedSpectralFrame_saddle_left_trace ha hx hq, ?_⟩
  have h := actualCyclicPhysicalFrameJumps hx hZero (saddleContour a q)
  by_cases hq' : q < 0
  · simpa only [ite_eq_left hq'] using h.1
  · simpa only [ite_eq_right hq'] using h.2.1

private lemma mem_saddleMinusSide_of_re_lt {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z.re < a) : z ∈ saddleMinusSide a := fun q _ => hz.trans_le (saddleContour_re_lower ha q)

private lemma real_upper_offset_coords (t e : ℝ) :
    ((t : ℂ) + (e : ℂ) * I).re = t ∧ ((t : ℂ) + (e : ℂ) * I).im = e := by
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

private lemma real_lower_offset_coords (t e : ℝ) :
    ((t : ℂ) + (e : ℂ) * (-I)).re = t ∧ ((t : ℂ) + (e : ℂ) * (-I)).im = -e := by
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im]

/-- The original intermediate frames on the positive real segment of the deformed contour. -/
theorem actualDeformedSpectralFrame_realSegment_traces {a : ℝ} (ha : 0 < a) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) {t : ℝ} (hl : -2 * a < t) (hr : t < a) :
    Tendsto (fun e : ℝ => actualDeformedSpectralFrame a x ((t : ℂ) + (e : ℂ) * I))
      (𝓝[>] 0) (𝓝 (actualCyclicUpperFrame (-1) x (t : ℂ))) ∧
    Tendsto (fun e : ℝ => actualDeformedSpectralFrame a x ((t : ℂ) + (e : ℂ) * (-I)))
      (𝓝[>] 0) (𝓝 (actualCyclicUpperFrame 2 x (t : ℂ))) := by
  have hp : 0 < Real.sqrt 3 * (t + 2 * a) := mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by linarith)
  constructor
  · apply tendsto_actualDeformedFrame_of_eventual_sector ha hx (tendsto_spectralRay_offset (t : ℂ) I) 1
    filter_upwards [self_mem_nhdsWithin] with e he
    let z := (t : ℂ) + (e : ℂ) * I
    obtain ⟨hRe, hIm⟩ := real_upper_offset_coords t e
    change z ∈ saddleMinusSide a ∧ 0 < z.im ∧ 0 < Real.sqrt 3 * (z.re + 2 * a) + z.im
    rw [hRe, hIm]
    exact ⟨mem_saddleMinusSide_of_re_lt ha (hRe.trans_lt hr), he, add_pos hp he⟩
  · apply tendsto_actualDeformedFrame_of_eventual_sector ha hx (tendsto_spectralRay_offset (t : ℂ) (-I)) 4
    filter_upwards [self_mem_nhdsWithin] with e he
    let z := (t : ℂ) + (e : ℂ) * (-I)
    obtain ⟨hRe, hIm⟩ := real_lower_offset_coords t e
    change z ∈ saddleMinusSide a ∧ z.im < 0 ∧ 0 < Real.sqrt 3 * (z.re + 2 * a) - z.im
    rw [hRe, hIm]
    exact ⟨mem_saddleMinusSide_of_re_lt ha (hRe.trans_lt hr), neg_neg_of_pos he,
      sub_pos.mpr ((neg_neg_of_pos he).trans hp)⟩

/-- The original exterior frames on the negative real cut. -/
theorem actualDeformedSpectralFrame_realCut_traces {a : ℝ} (ha : 0 < a) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) {t : ℝ} (ht : t < -2 * a) :
    Tendsto (fun e : ℝ => actualDeformedSpectralFrame a x ((t : ℂ) + (e : ℂ) * I))
      (𝓝[>] 0) (𝓝 (actualCyclicUpperFrame (-2) x (t : ℂ))) ∧
    Tendsto (fun e : ℝ => actualDeformedSpectralFrame a x ((t : ℂ) + (e : ℂ) * (-I)))
      (𝓝[>] 0) (𝓝 (actualCyclicUpperFrame 3 x (t : ℂ))) := by
  let b := Real.sqrt 3 * (t + 2 * a)
  have hb : b < 0 := mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (by norm_num)) (by linarith)
  have hr : t < a := by linarith
  constructor
  · apply tendsto_actualDeformedFrame_of_eventual_sector ha hx (tendsto_spectralRay_offset (t : ℂ) I) 2
    filter_upwards [Ioo_mem_nhdsGT (neg_pos.mpr hb)] with e he
    let z := (t : ℂ) + (e : ℂ) * I
    obtain ⟨hRe, hIm⟩ := real_upper_offset_coords t e
    change z ∈ saddleMinusSide a ∧ 0 < z.im ∧ Real.sqrt 3 * (z.re + 2 * a) + z.im < 0
    rw [hRe, hIm]
    exact ⟨mem_saddleMinusSide_of_re_lt ha (hRe.trans_lt hr), he.1, by linarith only [he.2]⟩
  · apply tendsto_actualDeformedFrame_of_eventual_sector ha hx (tendsto_spectralRay_offset (t : ℂ) (-I)) 3
    filter_upwards [Ioo_mem_nhdsGT (neg_pos.mpr hb)] with e he
    let z := (t : ℂ) + (e : ℂ) * (-I)
    obtain ⟨hRe, hIm⟩ := real_lower_offset_coords t e
    change z ∈ saddleMinusSide a ∧ z.im < 0 ∧ Real.sqrt 3 * (z.re + 2 * a) - z.im < 0
    rw [hRe, hIm]
    exact ⟨mem_saddleMinusSide_of_re_lt ha (hRe.trans_lt hr), neg_neg_of_pos he.1,
      by linarith only [he.2]⟩

/-- The upper physical Airy ray, parameterized by the horizontal displacement to the left. -/
def kapaevPhysicalUpperRay (a t : ℝ) : ℂ := ⟨-2 * a - t, Real.sqrt 3 * t⟩

/-- The lower physical Airy ray, parameterized by the horizontal displacement to the left. -/
def kapaevPhysicalLowerRay (a t : ℝ) : ℂ := ⟨-2 * a - t, -(Real.sqrt 3 * t)⟩

private lemma spectral_horizontal_offset_coords (z : ℂ) (e : ℝ) :
    (z + (e : ℂ)).re = z.re + e ∧ (z + (e : ℂ)).im = z.im := by simp

private lemma spectral_left_offset_coords (z : ℂ) (e : ℝ) :
    (z + (e : ℂ) * (-1)).re = z.re - e ∧ (z + (e : ℂ) * (-1)).im = z.im := by
  simp [sub_eq_add_neg]

/-- Both original entire frames along the upper exterior ray. -/
theorem actualDeformedSpectralFrame_upperRay_traces {a : ℝ} (ha : 0 < a) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) {t : ℝ} (ht : 0 < t) :
    let z := kapaevPhysicalUpperRay a t
    Tendsto (fun e : ℝ => actualDeformedSpectralFrame a x (z + (e : ℂ)))
      (𝓝[>] 0) (𝓝 (actualCyclicUpperFrame (-1) x z)) ∧
    Tendsto (fun e : ℝ => actualDeformedSpectralFrame a x (z + (e : ℂ) * (-1)))
      (𝓝[>] 0) (𝓝 (actualCyclicUpperFrame (-2) x z)) := by
  let z := kapaevPhysicalUpperRay a t
  have hRe : z.re = -2 * a - t := rfl
  have hIm : z.im = Real.sqrt 3 * t := rfl
  have hs : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · have hT : Tendsto (fun e : ℝ => z + (e : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
      simpa only [mul_one] using tendsto_spectralRay_offset z 1
    apply tendsto_actualDeformedFrame_of_eventual_sector ha hx hT 1
    filter_upwards [Ioo_mem_nhdsGT ha] with e he
    obtain ⟨hE, hI⟩ := spectral_horizontal_offset_coords z e
    change _ ∈ saddleMinusSide a ∧ 0 < (z + (e : ℂ)).im ∧
      0 < Real.sqrt 3 * ((z + (e : ℂ)).re + 2 * a) + (z + (e : ℂ)).im
    refine ⟨mem_saddleMinusSide_of_re_lt ha ?_, by rw [hI, hIm]; exact mul_pos hs ht, ?_⟩
    · rw [hE, hRe]
      linarith only [ha, ht, he.2]
    · rw [hE, hI, hRe, hIm]
      convert mul_pos hs he.1 using 1 <;> ring
  · apply tendsto_actualDeformedFrame_of_eventual_sector ha hx (tendsto_spectralRay_offset z (-1)) 2
    filter_upwards [self_mem_nhdsWithin] with e he
    obtain ⟨hE, hI⟩ := spectral_left_offset_coords z e
    change _ ∈ saddleMinusSide a ∧ 0 < (z + (e : ℂ) * (-1)).im ∧
      Real.sqrt 3 * ((z + (e : ℂ) * (-1)).re + 2 * a) + (z + (e : ℂ) * (-1)).im < 0
    refine ⟨mem_saddleMinusSide_of_re_lt ha ?_, by rw [hI, hIm]; exact mul_pos hs ht, ?_⟩
    · rw [hE, hRe]
      have he' : 0 < e := he
      linarith only [ha, ht, he']
    · rw [hE, hI, hRe, hIm]
      have he' : 0 < e := he
      convert neg_neg_of_pos (mul_pos hs he') using 1 <;> ring

/-- Both original entire frames along the lower exterior ray. -/
theorem actualDeformedSpectralFrame_lowerRay_traces {a : ℝ} (ha : 0 < a) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) {t : ℝ} (ht : 0 < t) :
    let z := kapaevPhysicalLowerRay a t
    Tendsto (fun e : ℝ => actualDeformedSpectralFrame a x (z + (e : ℂ)))
      (𝓝[>] 0) (𝓝 (actualCyclicUpperFrame 2 x z)) ∧
    Tendsto (fun e : ℝ => actualDeformedSpectralFrame a x (z + (e : ℂ) * (-1)))
      (𝓝[>] 0) (𝓝 (actualCyclicUpperFrame 3 x z)) := by
  let z := kapaevPhysicalLowerRay a t
  have hRe : z.re = -2 * a - t := rfl
  have hIm : z.im = -(Real.sqrt 3 * t) := rfl
  have hs : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · have hT : Tendsto (fun e : ℝ => z + (e : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
      simpa only [mul_one] using tendsto_spectralRay_offset z 1
    apply tendsto_actualDeformedFrame_of_eventual_sector ha hx hT 4
    filter_upwards [Ioo_mem_nhdsGT ha] with e he
    obtain ⟨hE, hI⟩ := spectral_horizontal_offset_coords z e
    change _ ∈ saddleMinusSide a ∧ (z + (e : ℂ)).im < 0 ∧
      0 < Real.sqrt 3 * ((z + (e : ℂ)).re + 2 * a) - (z + (e : ℂ)).im
    refine ⟨mem_saddleMinusSide_of_re_lt ha ?_, by rw [hI, hIm]; exact neg_neg_of_pos (mul_pos hs ht), ?_⟩
    · rw [hE, hRe]
      linarith only [ha, ht, he.2]
    · rw [hE, hI, hRe, hIm]
      convert mul_pos hs he.1 using 1 <;> ring
  · apply tendsto_actualDeformedFrame_of_eventual_sector ha hx (tendsto_spectralRay_offset z (-1)) 3
    filter_upwards [self_mem_nhdsWithin] with e he
    obtain ⟨hE, hI⟩ := spectral_left_offset_coords z e
    change _ ∈ saddleMinusSide a ∧ (z + (e : ℂ) * (-1)).im < 0 ∧
      Real.sqrt 3 * ((z + (e : ℂ) * (-1)).re + 2 * a) - (z + (e : ℂ) * (-1)).im < 0
    refine ⟨mem_saddleMinusSide_of_re_lt ha ?_, by rw [hI, hIm]; exact neg_neg_of_pos (mul_pos hs ht), ?_⟩
    · rw [hE, hRe]
      have he' : 0 < e := he
      linarith only [ha, ht, he']
    · rw [hE, hI, hRe, hIm]
      have he' : 0 < e := he
      convert neg_neg_of_pos (mul_pos hs he') using 1 <;> ring

end WP.Analysis.PainleveKapaevSaddleActual
