import Papers.WP.Proof.Local.MarkedSpatialTruncation

/-! A quantitative tail bound for the conditional moments along a path.
The clipping threshold and the exponential parameter are free. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape

def clipped (X : Slot → ℝ) (B : ℝ) (z : Slot) := min (X z) B

def fluctuation (X : Slot → ℝ) (B : ℝ) (z : Slot) :=
  clipped X B z - ∫ w, clipped X B w ∂slotLaw

theorem clip_estimates (X : Slot → ℝ) (hx : ∀ z, 0 ≤ X z)
    (hI : Integrable X slotLaw) (B : ℝ) (hb : 0 < B)
    (q : ℕ) (hQ : Integrable (fun z => X z ^ (q + 1)) slotLaw) :
    (∀ z, |fluctuation X B z| ≤ B) ∧
    (∫ z, fluctuation X B z ∂slotLaw) = 0 ∧
    |(∫ z, X z ∂slotLaw) - ∫ z, clipped X B z ∂slotLaw| ≤
      (∫ z, X z ^ (q + 1) ∂slotLaw) / B^q := by
  have h0 (z : Slot) : 0 ≤ clipped X B z := le_min (hx z) hb.le
  have h1 (z : Slot) : clipped X B z ≤ B := min_le_right _ _
  have hc : Integrable (clipped X B) slotLaw :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable B
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (h0 z)]; exact h1 z)
  have hn : 0 ≤ ∫ z, clipped X B z ∂slotLaw := integral_nonneg h0
  have hu : (∫ z, clipped X B z ∂slotLaw) ≤ B := by
    simpa using integral_mono hc (integrable_const B) h1
  refine ⟨fun z => ?_,?_,?_⟩
  · unfold fluctuation
    exact abs_sub_le_iff.mpr ⟨by linarith [h1 z],by linarith [h0 z]⟩
  · unfold fluctuation
    rw [integral_sub hc (integrable_const _)]
    simp
  · rw [abs_of_nonneg (sub_nonneg.mpr
      (integral_mono hc hI (fun z => min_le_left _ _))),
      ← integral_sub hI hc, ← integral_div]
    apply integral_mono (hI.sub hc) (hQ.div_const _)
    intro z
    change X z - min (X z) B ≤ X z ^ (q + 1) / B^q
    rw [le_div_iff₀ (pow_pos hb q),pow_succ']
    rcases le_total (X z) B with h|h
    · rw [min_eq_left h,sub_self,zero_mul]
      exact mul_nonneg (hx z) (pow_nonneg (hx z) _)
    · rw [min_eq_right h]
      exact mul_le_mul (sub_le_self _ hb.le) (pow_le_pow_left₀ hb.le h q)
        (pow_nonneg hb.le _) (hx z)

private theorem clip_transfer (p : List Slot) (X : Slot → ℝ) (B a b : ℝ)
    (hB : ∀ z ∈ p, X z ≤ B)
    (hb : |(∫ z, X z ∂slotLaw) - ∫ z, clipped X B z ∂slotLaw| ≤ b)
    (ha : a + p.length * b ≤ |(p.map X).sum - p.length * ∫ z, X z ∂slotLaw|) :
    a ≤ |(p.map (fluctuation X B)).sum| := by
  let c := ∫ z, clipped X B z ∂slotLaw
  have he (l : List Slot) (hl : ∀ z ∈ l, X z ≤ B) :
      (l.map (fluctuation X B)).sum = (l.map X).sum - l.length * c := by
    induction l with
    | nil => simp
    | cons z l ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,
        ih (fun w hw => hl w (List.mem_cons_of_mem z hw))]
      have hz : fluctuation X B z = X z - c := by
        rw [fluctuation,clipped,min_eq_left (hl z List.mem_cons_self)]
      rw [hz,Nat.cast_add,Nat.cast_one]
      ring
  rw [he p hB]
  let m := ∫ z, X z ∂slotLaw
  have hh := abs_sub_le (p.map X).sum (p.length*c) (p.length*m)
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p.length),abs_sub_comm c] at hh
  change |m-c| ≤ b at hb
  change a + p.length * b ≤ |(p.map X).sum - p.length*m| at ha
  linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) p.length)]

theorem hit_moment_bound (X : Slot → ℝ) (hx : ∀ z, 0 ≤ X z)
    (hI : Integrable X slotLaw) (q : ℕ)
    (hQ : Integrable (fun z => X z ^ (q + 1)) slotLaw)
    (d : ℕ) (a t B : ℝ) (hb : 0 < B) (ht : 0 ≤ t) (hTime : t * B ≤ 1) :
    let M := ∫ z, X z ^ (q + 1) ∂slotLaw
    originalOrdinaryMarkedWordLaw (hit d (fun p =>
      a + d * (M / B^q) ≤ |(p.map X).sum - d * ∫ z, X z ∂slotLaw|)) ≤
      d * ENNReal.ofReal M / ENNReal.ofReal (B ^ (q + 1)) +
        2 * ENNReal.ofReal (Real.exp (-t*a + d * (t^2 * B^2))) := by
  intro M
  obtain ⟨hX,hm,hbias⟩ := clip_estimates X hx hI B hb q hQ
  let F (z : Slot) := ENNReal.ofReal (X z ^ (q + 1))
  let H := ENNReal.ofReal (B ^ (q + 1))
  have hH : 0 < H := ENNReal.ofReal_pos.mpr (pow_pos hb _)
  have ht1 : originalOrdinaryMarkedWordLaw (hit d (fun p => ∃ z ∈ p, H ≤ F z)) ≤
      d * ENNReal.ofReal M / H := by
    apply (ENNReal.le_div_iff_mul_le (Or.inl hH.ne') (Or.inl ENNReal.ofReal_ne_top)).mpr
    rw [mul_comm]
    unfold M
    rw [ofReal_integral_eq_lintegral_ofReal hQ
      (ae_of_all _ fun z => pow_nonneg (hx z) _)]
    exact hit_large_slot F d H
  have hV : (∫ z, fluctuation X B z ^ 2 ∂slotLaw) ≤ B ^ 2 := by
    have hle (z : Slot) : fluctuation X B z ^ 2 ≤ B ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hX z) 2
    have hi : Integrable (fun z => fluctuation X B z ^ 2) slotLaw :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (B ^ 2)
        (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hle z)
    simpa using integral_mono hi (integrable_const _) hle
  have ht2 := hit_abs_le d (fluctuation X B) B t a (ae_of_all _ hX) hm ht hTime
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    (add_le_add ht1 (ht2.trans ?_)))
  · rintro w ⟨s,hs,p,hp,rfl,ha⟩
    by_cases hz : ∃ z ∈ p, H ≤ F z
    · exact Or.inl ⟨s,hs,p,hp,rfl,hz⟩
    refine Or.inr ⟨s,hs,p,hp,rfl,clip_transfer p X B a (M / B^q) ?_ hbias ha⟩
    intro z hzp
    exact le_of_not_gt fun h => hz ⟨z,hzp,
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hb.le h.le _)⟩
  · gcongr

theorem hit_slotMoment (r q : ℕ) (d : ℕ) (a t B : ℝ)
    (hb : 0 < B) (ht : 0 ≤ t) (hTime : t * B ≤ 1) :
    let M := ∫ z, slotMoment r z ^ (q + 1) ∂slotLaw
    let c := (oneStep (slotPower (r + 1))).toReal
    originalOrdinaryMarkedWordLaw (hit d (fun p =>
      a + d * (M / B^q) ≤ |(p.map (slotMoment r)).sum - d * c|)) ≤
      d * ENNReal.ofReal M / ENNReal.ofReal (B ^ (q + 1)) +
        2 * ENNReal.ofReal (Real.exp (-t*a + d * (t^2 * B^2))) := by
  have hi : Integrable (slotMoment r) slotLaw := by simpa using slotLaw_moment r 0
  have h := hit_moment_bound (slotMoment r) (fun _ => ENNReal.toReal_nonneg) hi q
    (slotLaw_moment r q) d a t B hb ht hTime
  rw [slotLaw_mean] at h
  exact h

theorem hit_variance (q : ℕ) (d : ℕ) (a t B : ℝ)
    (hb : 0 < B) (ht : 0 ≤ t) (hTime : t * B ≤ 1) :
    let M := ∫ z, slotMoment 1 z ^ (q + 1) ∂slotLaw
    originalOrdinaryMarkedWordLaw (hit d (fun p =>
      a + d * (M / B^q) ≤
        |(p.map (slotMoment 1)).sum - d * actualBlackKestenLabelSecondMoment.toReal|)) ≤
      d * ENNReal.ofReal M / ENNReal.ofReal (B ^ (q + 1)) +
        2 * ENNReal.ofReal (Real.exp (-t*a + d * (t^2 * B^2))) := by
  rw [← oneStep_variance]
  exact hit_slotMoment 1 q d a t B hb ht hTime

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
