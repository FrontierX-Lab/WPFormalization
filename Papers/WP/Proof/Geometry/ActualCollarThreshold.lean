import Papers.WP.Proof.Geometry.ShortPrimitiveDisjoint
import Papers.WP.Proof.Geometry.AxisMatrixIntersection
import Papers.WP.Proof.Geometry.DiagonalTraceBounds
import Papers.WP.Proof.Geometry.HyperbolicAxisUniqueness

/-! The original full short-geodesic threshold from the trace of the
actual commutator at an intersection of hyperbolic axes. -/
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicThin

open Set HyperbolicMargulis HyperbolicModel HyperbolicModel.Axial Classification AxisClassification
open HyperbolicCollar PrimitiveRoots PrimitiveAxisBridge WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel.Axial.Uniqueness

private theorem canonical_frame_diagonal (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) :
    inFrame (conjugator A hA) A = diagonal (traceLength A) ∨
      inFrame (conjugator A hA) A = -diagonal (traceLength A) := by
  rcases conjugator_spec A hA with h | h
  · left
    simpa only [inFrame_conjugate] using congrArg (inFrame (conjugator A hA)) h
  · right
    simpa only [inFrame_neg, inFrame_conjugate] using congrArg (inFrame (conjugator A hA)) h

private theorem short_canonical_diagonal (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (hL : traceLength A < 2 * Real.arsinh 1) :
    let M := inFrame (conjugator A hA) A
    M 0 1 = 0 ∧ M 1 0 = 0 ∧ 0 < (M 0 0 - M 1 1) ^ 2 ∧ (M 0 0 - M 1 1) ^ 2 < 4 := by
  let l := traceLength A
  have hsin : 0 < Real.sinh (l / 2) := Real.sinh_pos_iff.mpr (by
    have h := traceLength_pos A hA
    dsimp [l]
    linarith)
  have hsin' : Real.sinh (l / 2) < 1 := by
    rw [← Real.sinh_arsinh 1]
    exact Real.sinh_lt_sinh.mpr (by dsimp [l]; linarith)
  have hSq : (2 * Real.sinh (l / 2)) ^ 2 < 4 := by nlinarith
  have hdiff : (diagonal l) 0 0 - (diagonal l) 1 1 = 2 * Real.sinh (l / 2) := by
    change Real.exp (l / 2) - (Real.exp (l / 2))⁻¹ = _
    rw [← Real.exp_neg, Real.sinh_eq]
    ring
  rcases canonical_frame_diagonal A hA with h | h
  · dsimp only
    rw [h, hdiff]
    refine ⟨?_, ?_, by positivity, hSq⟩ <;> simp [diagonal_val]
  · dsimp only
    rw [h]
    have hneg : (-diagonal l) 0 0 - (-diagonal l) 1 1 = -(2 * Real.sinh (l / 2)) := by
      change -(diagonal l) 0 0 - (-(diagonal l) 1 1) = _
      linarith only [hdiff]
    rw [hneg, neg_sq]
    refine ⟨?_, ?_, by positivity, hSq⟩ <;> simp [diagonal_val]

/-- Two intersecting original hyperbolic axes at the printed collar
threshold have commuting deck elements. The strict length assumption
makes a transverse intersection give an elliptic commutator. -/
theorem actual_short_axes_meet_commute
    (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
    (γ δ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val|)
    (hγL : traceLength (γ : SL(2, ℝ)) < 2 * Real.arsinh 1)
    (hδL : traceLength (δ : SL(2, ℝ)) < 2 * Real.arsinh 1)
    (s t : ℝ) (hMeet : hyperbolicAxis γ hγ s = hyperbolicAxis δ hδ t) :
    Commute γ δ := by
  let P := conjugator γ hγ
  let Q := conjugator δ hδ
  let C := P⁻¹ * Q
  let A := inFrame P γ
  let D := inFrame Q δ
  let B := inFrame P δ
  obtain ⟨ha, ha', hApos, hAsmall⟩ := short_canonical_diagonal γ hγ hγL
  obtain ⟨hd, hd', hDpos, hDsmall⟩ := short_canonical_diagonal δ hδ hδL
  have hB : B = C * D * C⁻¹ := by dsimp [B, C, D, inFrame]; group
  have hAx : axis s = C • axis t := by
    have h := congrArg (fun p : ℍ => P⁻¹ • p) hMeet
    simpa only [hyperbolicAxis, conjugateAxis, P, Q, C, mul_smul, inv_smul_smul] using h
  let p := C 0 0 * C 1 0
  let q := C 0 1 * C 1 1
  have hsum : p * Real.exp t ^ 2 + q = 0 := by
    have hr : (C • axis t).re = 0 := by rw [← hAx]; rfl
    have hn : p * Real.exp t + q / Real.exp t = 0 := by
      change C 0 0 * C 1 0 * Real.exp t + C 0 1 * C 1 1 / Real.exp t = 0
      rw [← smul_axis_re_div_im, hr, zero_div]
    have h := congrArg (fun x : ℝ => x * Real.exp t) hn
    simpa only [pow_two, add_mul, mul_assoc, div_mul_cancel₀ _ (Real.exp_ne_zero _), zero_mul] using h
  have hq : q = -(p * Real.exp t ^ 2) := by linarith only [hsum]
  have hdet : C 0 0 * C 1 1 - C 0 1 * C 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using C.property
  by_cases hp : p = 0
  · have hq0 : q = 0 := by simp [hq, hp]
    have hrow : C 0 0 * C 0 1 = 0 ∧ C 1 0 * C 1 1 = 0 := by
      rcases mul_eq_zero.mp hp with hc | hc
      · have hc01 : C 0 1 ≠ 0 := by intro h; simp [hc, h] at hdet
        have hc11 : C 1 1 = 0 := (mul_eq_zero.mp hq0).resolve_left hc01
        simp [hc, hc11]
      · have hc11 : C 1 1 ≠ 0 := by intro h; simp [hc, h] at hdet
        have hc01 : C 0 1 = 0 := (mul_eq_zero.mp hq0).resolve_right hc11
        simp [hc, hc01]
    obtain ⟨_, h01, h10, _⟩ := conjugate_diagonal_entries D C hd hd'
    have hBdiag : B 0 1 = 0 ∧ B 1 0 = 0 := by
      rw [hB, h01, h10, neg_mul, hrow.1, hrow.2]
      simp
    apply Subtype.ext
    exact (commute_of_inFrame P γ δ (commute_diagonal_matrices A B ⟨ha, ha'⟩ hBdiag)).eq
  · have hcoeff : 0 < -(1 + C 0 1 * C 1 0) * (C 0 1 * C 1 0) := by
      have hpos : 0 < -(p * q) := by
        rw [hq, mul_neg, neg_neg, show p * (p * Real.exp t ^ 2) = p^2 * Real.exp t ^ 2 by ring]
        exact mul_pos (sq_pos_of_ne_zero hp) (by positivity)
      have he : -(p * q) = -(C 0 0 * C 1 1) * (C 0 1 * C 1 0) := by dsimp [p, q]; ring
      rwa [he, show C 0 0 * C 1 1 = 1 + C 0 1 * C 1 0 by linarith] at hpos
    have hcoeffbound : -(1 + C 0 1 * C 1 0) * (C 0 1 * C 1 0) ≤ 1 / 4 := by
      nlinarith only [sq_nonneg (C 0 1 * C 1 0 + 1 / 2)]
    have hOffdiag : 0 < B 0 1 * B 1 0 ∧ B 0 1 * B 1 0 < 1 := by
      rw [hB, conjugate_diagonal_offdiag_product D C hd hd']
      refine ⟨mul_pos hcoeff hDpos, ?_⟩
      calc
        _ ≤ (1 / 4) * (D 0 0 - D 1 1)^2 := mul_le_mul_of_nonneg_right hcoeffbound hDpos.le
        _ < 1 := by linarith only [hDsmall]
    have hlower : 0 < (B 0 1 * B 1 0) * (A 0 0 - A 1 1)^2 := mul_pos hOffdiag.1 hApos
    have hupper : (B 0 1 * B 1 0) * (A 0 0 - A 1 1)^2 < 4 :=
      (mul_lt_mul_of_pos_right hOffdiag.2 hApos).trans_le (by simpa only [one_mul] using hAsmall.le)
    have htr := diagonal_trace_commutator A B ha ha'
    have helliptic : |Matrix.trace (A * B * A⁻¹ * B⁻¹).val| < 2 := by
      apply abs_lt.mpr
      constructor <;> linarith only [hlower, hupper, htr]
    change |Matrix.trace (inFrame P γ * inFrame P δ * (inFrame P γ)⁻¹ * (inFrame P δ)⁻¹).val| < 2 at helliptic
    rw [inFrame_commutator, trace_inFrame] at helliptic
    exact (not_lt_of_ge (FreeLoops.abs_trace_ge_two Γ (γ * δ * γ⁻¹ * δ⁻¹)) helliptic).elim

private theorem translated_short_axes_commute
    (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] (γ δ b : Γ)
    (a d : ℝ → ℍ) (ha : Isometry a) (hd : Isometry d)
    (L M : ℝ) (hL : 0 < L) (hM : 0 < M)
    (hShortL : L < 2 * Real.arsinh 1) (hShortM : M < 2 * Real.arsinh 1)
    (hγ : ∀ t, (γ : SL(2, ℝ)) • a t = a (t + L))
    (hδ : ∀ t, (δ : SL(2, ℝ)) • d t = d (t + M)) (s t : ℝ)
    (hMeet : a s = (b : SL(2, ℝ)) • d t) : Commute γ (b * δ * b⁻¹) := by
  let η := b * δ * b⁻¹
  let e (r : ℝ) := (b : SL(2, ℝ)) • d r
  have he : Isometry e := (isometry_smul ℍ (b : SL(2, ℝ))).comp hd
  have hη (r : ℝ) : (η : SL(2, ℝ)) • e r = e (r + M) := by
    change ((b : SL(2, ℝ)) * δ * (b : SL(2, ℝ))⁻¹) • ((b : SL(2, ℝ)) • d r) = _
    rw [mul_smul, mul_smul, inv_smul_smul, hδ]
  have hA := hyperbolic_of_positive_axis γ a ha L hL hγ
  have hD := hyperbolic_of_positive_axis η e he M hM hη
  have hLenA : traceLength (γ : SL(2, ℝ)) = L :=
    (translationLength_eq_traceLength γ hA).symm.trans (period_eq_translationLength γ a ha L hL hγ).symm
  have hLenD : traceLength (η : SL(2, ℝ)) = M :=
    (translationLength_eq_traceLength η hD).symm.trans (period_eq_translationLength η e he M hM hη).symm
  obtain ⟨x, hx⟩ := axis_eq_shift γ hA a ha L hL hγ
  obtain ⟨y, hy⟩ := axis_eq_shift η hD e he M hM hη
  exact actual_short_axes_meet_commute Γ γ η hA hD (hLenA.symm ▸ hShortL) (hLenD.symm ▸ hShortM)
    (s + x) (t + y) ((hx s).symm.trans (hMeet.trans (hy t)))

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private abbrev axisDeck (u : PrimitiveAxis (DeckGroup Γ) univ) := (deckEquiv Γ).symm u.deck

omit [DiscreteTopology Γ] in
private theorem axisDeck_translates (u : PrimitiveAxis (DeckGroup Γ) univ) (s : ℝ) :
    (axisDeck Γ u : SL(2, ℝ)) • u.axis s = u.axis (s + u.period) := by
  have h := u.translates s
  rw [show u.deck = deckEquiv Γ (axisDeck Γ u) from ((deckEquiv Γ).apply_symm_apply u.deck).symm,
    deckEquiv_apply] at h
  exact h

omit [DiscreteTopology Γ] in
private theorem axisDeck_primitive (u : PrimitiveAxis (DeckGroup Γ) univ)
    (α : Γ) (m : ℕ) (hm : 2 ≤ m) : α ^ m ≠ axisDeck Γ u := by
  intro h
  apply u.primitive (deckEquiv Γ α) m hm
  simpa only [map_pow, EquivLike.apply_eq_iff_eq, MulEquiv.apply_symm_apply] using congrArg (deckEquiv Γ) h

/-- Exact half-open-period simplicity of each short primitive geodesic on
its original quotient, up to the full printed collar threshold. -/
theorem actual_full_short_primitive_axis_injOn (u : PrimitiveAxis (DeckGroup Γ) univ)
    (hShort : u.period < 2 * Real.arsinh 1) :
    InjOn (OrbitSurface.projection Γ ∘ u.axis) (Ico 0 u.period) := by
  let γ := axisDeck Γ u
  have htr := axisDeck_translates Γ u
  have hp := axisDeck_primitive Γ u
  have hA := hyperbolic_of_positive_axis γ u.axis u.isometry u.period u.period_pos htr
  intro s hs t ht he
  obtain ⟨b, hb⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp he
  change (b : SL(2, ℝ)) • u.axis s = u.axis t at hb
  have hc := translated_short_axes_commute Γ γ γ b u.axis u.axis u.isometry u.isometry
    u.period u.period u.period_pos u.period_pos hShort hShort htr htr t s hb.symm
  have hbγ := commute_of_commute_conjugate_hyperbolic Γ b γ hA hc
  obtain ⟨n, hn⟩ := (commute_iff_zpow_of_primitive_root Γ γ γ hA hp 1
    (by norm_num) (by simp) b).mp hbγ
  have he' : u.axis t = (γ : SL(2, ℝ)) ^ n • u.axis s := by
    simpa only [hn, Subgroup.coe_zpow] using hb.symm
  rw [zpow_smul_axis _ _ _ htr] at he'
  have hparam := u.isometry.injective he'
  have hnlt : (n : ℝ) < 1 := (mul_lt_mul_iff_left₀ u.period_pos).mp (by
    nlinarith only [hparam, hs.1, ht.2])
  have hngt : (-1 : ℝ) < (n : ℝ) := (mul_lt_mul_iff_left₀ u.period_pos).mp (by
    nlinarith only [hparam, hs.2, ht.1])
  have hn0 : n = 0 := by
    have h₁ : n < 1 := by exact_mod_cast hnlt
    have h₂ : -1 < n := by exact_mod_cast hngt
    omega
  simpa only [hn0, Int.cast_zero, zero_mul, add_zero] using hparam.symm

/-- Distinct primitive classes below the full original collar threshold
have disjoint actual traces. Each trace includes both orientations. -/
theorem actual_full_short_classes_disjoint (c d : Classes.Primitive Γ)
    (hc : Classes.length Γ c < 2 * Real.arsinh 1)
    (hd : Classes.length Γ d < 2 * Real.arsinh 1) (hne : c ≠ d) :
    Disjoint (Classes.trace Γ c) (Classes.trace Γ d) := by
  apply Set.disjoint_left.mpr
  let u := Classes.representative Γ c
  let v := Classes.representative Γ d
  rintro p ⟨_, ⟨s, rfl⟩, hs⟩ ⟨_, ⟨t, rfl⟩, ht⟩
  obtain ⟨b, hb⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp (ht.trans hs.symm)
  let γ := axisDeck Γ u
  let δ := axisDeck Γ v
  let η := b * δ * b⁻¹
  have htr := axisDeck_translates Γ u
  have hA := hyperbolic_of_positive_axis γ u.axis u.isometry u.period u.period_pos htr
  have hComm := translated_short_axes_commute Γ γ δ b u.axis v.axis u.isometry v.isometry
    u.period v.period u.period_pos v.period_pos hc hd htr (axisDeck_translates Γ v) s t hb.symm
  obtain ⟨n, hn⟩ := (commute_iff_zpow_of_primitive_root Γ γ γ hA (axisDeck_primitive Γ u)
    1 (by norm_num) (by simp) η).mp hComm.symm
  have hpη := FreeLoops.primitive_of_conjugate b δ (axisDeck_primitive Γ v)
  have hEq : Classes.classOf Γ u = Classes.classOf Γ v := by
    apply (Classes.class_eq_iff Γ u v).mpr
    refine ⟨deckEquiv Γ b⁻¹, ?_⟩
    have hu : deckEquiv Γ γ = u.deck := (deckEquiv Γ).apply_symm_apply _
    have hv : deckEquiv Γ δ = v.deck := (deckEquiv Γ).apply_symm_apply _
    rcases FreeLoops.eq_or_inv_of_primitive_zpow γ η hpη n hn with h | h
    · have hδ : δ = b⁻¹ * γ * b := by rw [← h]; dsimp [η]; group
      exact Or.inl (by simpa only [map_mul, map_inv, hu, hv, inv_inv] using congrArg (deckEquiv Γ) hδ)
    · have hδ : δ = b⁻¹ * γ⁻¹ * b := by rw [← h]; dsimp [η]; group
      exact Or.inr (by simpa only [map_mul, map_inv, hu, hv, inv_inv] using congrArg (deckEquiv Γ) hδ)
  exact hne (by simpa only [u, v, Classes.class_representative] using hEq)

end WP.Geometry.HyperbolicThin
