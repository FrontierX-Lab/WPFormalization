import Papers.WP.Proof.Geometry.HyperbolicClassification

noncomputable section

open scoped UpperHalfPlane MatrixGroups
open Set

namespace WP.Geometry.HyperbolicModel.Axial.Uniqueness

open Classification

/-- Iterated displacement is bounded by the sum of actual single-step
displacements. No compactness or finite-area input occurs. -/
theorem dist_pow_smul_le (g : SL(2, ℝ)) (z : ℍ) (n : ℕ) :
    dist z (g ^ n • z) ≤ n * dist z (g • z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      dist z (g ^ (n + 1) • z) ≤ dist z (g ^ n • z) +
          dist (g ^ n • z) (g ^ (n + 1) • z) := dist_triangle _ _ _
      _ = dist z (g ^ n • z) + dist z (g • z) := by
        rw [pow_succ, mul_smul, (isometry_smul ℍ (g ^ n)).dist_eq]
      _ ≤ (n + 1 : ℕ) * dist z (g • z) := by push_cast; linarith

theorem pow_smul_axis (g : SL(2, ℝ)) (a : ℝ → ℍ) (P : ℝ)
    (htrans : ∀ t, g • a t = a (t + P)) (n : ℕ) (t : ℝ) :
    g ^ n • a t = a (t + n * P) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, ih, htrans]
    congr 1
    push_cast
    ring

/-- The positive period of any actual isometric axis bounds below every
actual displacement, proved using iteration and the Archimedean property. -/
theorem period_le_displacement (g : SL(2, ℝ)) (a : ℝ → ℍ) (ha : Isometry a)
    (P : ℝ) (hP : 0 < P) (htrans : ∀ t, g • a t = a (t + P)) (z : ℍ) :
    P ≤ dist z (g • z) := by
  have hbound (n : ℕ) : (n : ℝ) * P ≤ 2 * dist (a 0) z + n * dist z (g • z) := by
    have haxis : dist (a 0) (g ^ n • a 0) = (n : ℝ) * P := by
      rw [pow_smul_axis g a P htrans, ha.dist_eq, Real.dist_eq]
      simp [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hP.le)]
    calc
      (n : ℝ) * P = dist (a 0) (g ^ n • a 0) := haxis.symm
      _ ≤ dist (a 0) z + (dist z (g ^ n • z) + dist (g ^ n • z) (g ^ n • a 0)) :=
        (dist_triangle (a 0) z (g ^ n • a 0)).trans
          (add_le_add le_rfl (dist_triangle z (g ^ n • z) (g ^ n • a 0)))
      _ = 2 * dist (a 0) z + dist z (g ^ n • z) := by
        rw [(isometry_smul ℍ (g ^ n)).dist_eq, dist_comm z (a 0)]
        ring
      _ ≤ 2 * dist (a 0) z + n * dist z (g • z) :=
        add_le_add le_rfl (dist_pow_smul_le g z n)
  by_contra h
  have hp : 0 < P - dist z (g • z) := sub_pos.mpr (lt_of_not_ge h)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * dist (a 0) z / (P - dist z (g • z)))
  have hn' := (div_lt_iff₀ hp).mp hn
  nlinarith only [hn', hbound n]

/-- Any isometric positive-period axis has period equal to the previously
defined actual displacement infimum. This proves period compatibility. -/
theorem period_eq_translationLength (g : SL(2, ℝ)) (a : ℝ → ℍ) (ha : Isometry a)
    (P : ℝ) (hP : 0 < P) (htrans : ∀ t, g • a t = a (t + P)) :
    P = translationLength g := by
  symm
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨a 0, ?_⟩
    dsimp only
    rw [htrans, ha.dist_eq, Real.dist_eq]
    simpa using abs_of_pos hP
  · rintro _ ⟨z, rfl⟩
    exact period_le_displacement g a ha P hP htrans z

theorem mem_range_axis_iff (z : ℍ) : z ∈ range axis ↔ z.re = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    rfl
  · intro hz
    refine ⟨Real.log z.im, ?_⟩
    apply UpperHalfPlane.ext_re_im
    · exact hz.symm
    · simpa using Real.exp_log z.im_pos

/-- The minimum-displacement locus of a nontrivial diagonal hyperbolic
translation is exactly the actual imaginary axis. -/
theorem diagonal_minimum_iff (L : ℝ) (hL : L ≠ 0) (z : ℍ) :
    dist z (diagonal L • z) = |L| ↔ z ∈ range axis := by
  constructor
  · intro hd
    apply (mem_range_axis_iff z).mpr
    have hsame : dist z (diagonal L • z) =
        dist (axis (Real.log z.im)) (diagonal L • axis (Real.log z.im)) :=
      hd.trans (diagonal_axis_displacement _ _).symm
    have hc := congrArg Real.cosh hsame
    rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist'] at hc
    simp only [diagonal_smul, UpperHalfPlane.pos_real_re, UpperHalfPlane.pos_real_im,
      axis_re, axis_im, Real.exp_log z.im_pos, mul_zero, sub_zero] at hc
    have hden : 2 * z.im * (Real.exp L * z.im) ≠ 0 := by positivity
    have hnum := (div_left_inj' hden).mp hc
    have hsq : (z.re - Real.exp L * z.re) ^ 2 = 0 := by linarith only [hnum]
    have hz : (1 - Real.exp L) * z.re = 0 := by
      have := sq_eq_zero_iff.mp hsq
      nlinarith only [this]
    have he : 1 - Real.exp L ≠ 0 := by
      intro he
      apply hL
      apply Real.exp_injective
      simpa only [Real.exp_zero] using (sub_eq_zero.mp he).symm
    exact (mul_eq_zero.mp hz).resolve_left he
  · rintro ⟨t, rfl⟩
    exact diagonal_axis_displacement L t

theorem displacement_via_conjugator (g : SL(2, ℝ))
    (hg : 2 < |Matrix.trace g.val|) (z : ℍ) :
    dist z (g • z) = dist ((conjugator g hg)⁻¹ • z)
      (diagonal (traceLength g) • ((conjugator g hg)⁻¹ • z)) := by
  have hd : dist z (g • z) =
      dist z ((conjugator g hg * diagonal (traceLength g) * (conjugator g hg)⁻¹) • z) := by
    rcases conjugator_spec g hg with h | h
    · exact congrArg (fun A : SL(2, ℝ) => dist z (A • z)) h
    · exact (congrArg (fun A : SL(2, ℝ) => dist z (A • z)) h).trans
        (by rw [neg_smul])
  exact hd.trans (conjugate_displacement _ _ _)

/-- For every actual hyperbolic matrix, its actual constructed axis is exactly
its minimum-displacement locus. -/
theorem hyperbolic_minimum_iff (g : SL(2, ℝ))
    (hg : 2 < |Matrix.trace g.val|) (z : ℍ) :
    dist z (g • z) = translationLength g ↔ z ∈ range (hyperbolicAxis g hg) := by
  have hL := traceLength_pos g hg
  have hmin : dist ((conjugator g hg)⁻¹ • z)
      (diagonal (traceLength g) • ((conjugator g hg)⁻¹ • z)) = traceLength g ↔
      (conjugator g hg)⁻¹ • z ∈ range axis := by
    simpa only [abs_of_pos hL] using
      diagonal_minimum_iff (traceLength g) hL.ne' ((conjugator g hg)⁻¹ • z)
  rw [displacement_via_conjugator g hg z, translationLength_eq_traceLength g hg, hmin]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    change conjugator g hg • axis t = z
    rw [ht, smul_inv_smul]
  · rintro ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    change axis t = (conjugator g hg)⁻¹ • (conjugator g hg • axis t)
    rw [inv_smul_smul]

theorem axis_displacement (g : SL(2, ℝ)) (a : ℝ → ℍ) (ha : Isometry a)
    (P : ℝ) (hP : 0 < P) (htrans : ∀ t, g • a t = a (t + P)) (t : ℝ) :
    dist (a t) (g • a t) = P := by
  rw [htrans, ha.dist_eq, Real.dist_eq]
  simpa using abs_of_pos hP

/-- Any positive-period isometric axis of a hyperbolic matrix is the
constructed axis with only its parameter origin shifted. -/
theorem axis_eq_shift (g : SL(2, ℝ)) (hg : 2 < |Matrix.trace g.val|)
    (a : ℝ → ℍ) (ha : Isometry a) (P : ℝ) (hP : 0 < P)
    (htrans : ∀ t, g • a t = a (t + P)) :
    ∃ s : ℝ, ∀ t : ℝ, a t = hyperbolicAxis g hg (t + s) := by
  have hperiod := period_eq_translationLength g a ha P hP htrans
  have hmem (t : ℝ) : a t ∈ range (hyperbolicAxis g hg) :=
    (hyperbolic_minimum_iff g hg (a t)).mp
      ((axis_displacement g a ha P hP htrans t).trans hperiod)
  obtain ⟨s, hs⟩ := hmem 0
  refine ⟨s, fun t => ?_⟩
  obtain ⟨r, hr⟩ := hmem t
  have hAP : a P = hyperbolicAxis g hg (s + P) := by
    calc
      a P = g • a 0 := by simpa using (htrans 0).symm
      _ = g • hyperbolicAxis g hg s := congrArg (g • ·) hs.symm
      _ = hyperbolicAxis g hg (s + P) := by
        rw [hyperbolicAxis_translates, ← hperiod]
  have h0 := ha.dist_eq t 0
  rw [← hr, ← hs, (isometry_hyperbolicAxis g hg).dist_eq] at h0
  have h1 := ha.dist_eq t P
  rw [← hr, hAP, (isometry_hyperbolicAxis g hg).dist_eq] at h1
  have h0sq := congrArg (fun x : ℝ => x ^ 2) h0
  have h1sq := congrArg (fun x : ℝ => x ^ 2) h1
  simp only [Real.dist_eq, sq_abs, sub_zero] at h0sq h1sq
  have hzero : (r - s - t) * P = 0 := by nlinarith only [h0sq, h1sq]
  have hrs : r = t + s := by
    have := (mul_eq_zero.mp hzero).resolve_right hP.ne'
    linarith only [this]
  exact hr.symm.trans (congrArg (hyperbolicAxis g hg) hrs)

theorem range_axis_eq (g : SL(2, ℝ)) (hg : 2 < |Matrix.trace g.val|)
    (a : ℝ → ℍ) (ha : Isometry a) (P : ℝ) (hP : 0 < P)
    (htrans : ∀ t, g • a t = a (t + P)) :
    range a = range (hyperbolicAxis g hg) := by
  obtain ⟨s, hs⟩ := axis_eq_shift g hg a ha P hP htrans
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t + s, (hs t).symm⟩
  · rintro ⟨t, rfl⟩
    refine ⟨t - s, ?_⟩
    rw [hs, sub_add_cancel]

theorem trace_inv (g : SL(2, ℝ)) : Matrix.trace (g⁻¹).val = Matrix.trace g.val := by
  change Matrix.trace (Matrix.adjugate g.val) = Matrix.trace g.val
  simp only [Matrix.trace_fin_two, Matrix.adjugate_fin_two]
  change g 1 1 + g 0 0 = g 0 0 + g 1 1
  ring

/-- The inverse acts on the same axis with reversed parameter direction. -/
theorem inverse_axis_translates (g : SL(2, ℝ)) (a : ℝ → ℍ) (P : ℝ)
    (htrans : ∀ t, g • a t = a (t + P)) (t : ℝ) :
    g⁻¹ • a (-t) = a (-(t + P)) := by
  apply (isometry_smul ℍ g).injective
  dsimp only
  rw [smul_inv_smul, htrans]
  congr 1
  ring

theorem period_eq_of_conjugate_or_inverse (g k : SL(2, ℝ))
    (a b : ℝ → ℍ) (ha : Isometry a) (hb : Isometry b) (P Q : ℝ)
    (hP : 0 < P) (hQ : 0 < Q)
    (hga : ∀ t, g • a t = a (t + P)) (hkb : ∀ t, k • b t = b (t + Q))
    (hrel : ∃ c : SL(2, ℝ), k = c * g * c⁻¹ ∨ k = c * g⁻¹ * c⁻¹) : P = Q := by
  rw [period_eq_translationLength g a ha P hP hga,
    period_eq_translationLength k b hb Q hQ hkb]
  obtain ⟨c, h | h⟩ := hrel
  · rw [h, translationLength_conjugate]
  · rw [h, translationLength_conjugate, translationLength_inv]

namespace Quotient

open OrbitSurface

variable (Γ : Subgroup SL(2, ℝ))

theorem projected_range_smul (c : Γ) (a : ℝ → ℍ) :
    projection Γ '' range (fun t => c • a t) = projection Γ '' range a := by
  rw [← Set.range_comp, ← Set.range_comp]
  congr 1
  funext t
  exact projection_smul Γ c (a t)

theorem range_reverse (a : ℝ → ℍ) : range (fun t : ℝ => a (-t)) = range a := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨-t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨-t, by simp⟩

/-- Real axes of conjugate deck elements have the same projected geometric
trace in the existing orbit surface. No compactness assumption is needed. -/
theorem projected_range_eq_of_conjugate (g k c : Γ)
    (hg : 2 < |Matrix.trace (g : SL(2, ℝ)).val|)
    (a b : ℝ → ℍ) (ha : Isometry a) (hb : Isometry b) (P Q : ℝ)
    (hP : 0 < P) (hQ : 0 < Q)
    (hga : ∀ t, (g : SL(2, ℝ)) • a t = a (t + P))
    (hkb : ∀ t, (k : SL(2, ℝ)) • b t = b (t + Q))
    (hconj : k = c * g * c⁻¹) : projection Γ '' range a = projection Γ '' range b := by
  have hc : (k : SL(2, ℝ)) = (c : SL(2, ℝ)) * g * (c : SL(2, ℝ))⁻¹ :=
    congrArg Subtype.val hconj
  have hk : 2 < |Matrix.trace (k : SL(2, ℝ)).val| := by
    rw [hc, trace_conjugate]
    exact hg
  have hca : Isometry (fun t => (c : SL(2, ℝ)) • a t) := (isometry_smul ℍ _).comp ha
  have ht (t : ℝ) : (k : SL(2, ℝ)) • ((c : SL(2, ℝ)) • a t) =
      (c : SL(2, ℝ)) • a (t + P) := by
    rw [hc, mul_smul, mul_smul, inv_smul_smul, hga]
  have hr : range (fun t => (c : SL(2, ℝ)) • a t) = range b :=
    (range_axis_eq k hk _ hca P hP ht).trans (range_axis_eq k hk b hb Q hQ hkb).symm
  calc
    projection Γ '' range a = projection Γ '' range (fun t => (c : SL(2, ℝ)) • a t) :=
      (projected_range_smul Γ c a).symm
    _ = projection Γ '' range b := congrArg (projection Γ '' ·) hr

/-- The complete conjugate-or-inverse trace compatibility needed for
unoriented geodesics, proved for actual axes and the original projection. -/
theorem projected_range_eq_of_conjugate_or_inverse (g k : Γ)
    (hg : 2 < |Matrix.trace (g : SL(2, ℝ)).val|)
    (a b : ℝ → ℍ) (ha : Isometry a) (hb : Isometry b) (P Q : ℝ)
    (hP : 0 < P) (hQ : 0 < Q)
    (hga : ∀ t, (g : SL(2, ℝ)) • a t = a (t + P))
    (hkb : ∀ t, (k : SL(2, ℝ)) • b t = b (t + Q))
    (hrel : ∃ c : Γ, k = c * g * c⁻¹ ∨ k = c * g⁻¹ * c⁻¹) :
    projection Γ '' range a = projection Γ '' range b := by
  obtain ⟨c, h | h⟩ := hrel
  · exact projected_range_eq_of_conjugate Γ g k c hg a b ha hb P Q hP hQ hga hkb h
  · have hginv : 2 < |Matrix.trace ((g⁻¹ : Γ) : SL(2, ℝ)).val| := by
      change 2 < |Matrix.trace ((g : SL(2, ℝ))⁻¹).val|
      rw [trace_inv]
      exact hg
    have hrev : Isometry (fun t : ℝ => a (-t)) := ha.comp (Isometry.of_dist_eq
      (fun s t => by simp only [dist_neg_neg]))
    have hr := projected_range_eq_of_conjugate Γ g⁻¹ k c hginv
      (fun t => a (-t)) b hrev hb P Q hP hQ
      (inverse_axis_translates g a P hga) hkb h
    simpa only [range_reverse] using hr

end Quotient

end WP.Geometry.HyperbolicModel.Axial.Uniqueness
