import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapNonstarHistogram
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapNonstarNormalizedWeights
import Papers.WP.Proof.Critical.SupercriticalEndpointWaists.CapScoreNesting

/-! The moving compact-mark nonstar block of Appendix P.1 tends to zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.DenseAllrCutCode
open WP WP.Critical WP.External WP.RandomGeometry
open WP.V5.DenseGeometry WP.V5.DenseCapCount WP.V5.DenseShifts WP.V5.DenseScales WP.V5.EndpointWaists
open Finset Set MeasureTheory Filter
open scoped BigOperators ENNReal Classical _root_.Topology
universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    {g n r : ℕ} {a b : Fin r → ℝ}

private def capHistogramTerm (hg : 1 ≤ g) (q : RootedCutShape r) (h : Fin (r+1) →₀ ℕ) : ℝ :=
  if actualRemainderHistogram T (n := n) (a := a) (b := b) hg q h then
    ((n.factorial : ℝ) / ∏ v : Fin (r+1), ((h v).factorial : ℝ)) *
      (nonstarHistogramVolume P g r q h / volumeModel P g n) else 0

private theorem histogram_remove_root (n r : ℕ)
    (E : Finset (Fin (r+1) →₀ ℕ)) (hE : E ⊆ finsuppAntidiag Finset.univ n)
    (f : (Fin r → ℕ) → ℝ) :
    ∃ S : Finset (Fin r → Fin (n+1)), (∑ h ∈ E, f (fun i => h i.succ)) =
      ∑ j ∈ S, f (fun i => (j i).val) := by
  -- Reindex by the nonroot slot vector. The root slot is determined by the sum n.
  let e : {h // h ∈ E} ↪ (Fin r → Fin (n+1)) := ⟨fun h i =>
    ⟨h.val i.succ, Nat.lt_succ_of_le (by
      rw [← (mem_finsuppAntidiag.mp (hE h.property)).1]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i.succ))⟩, by
    intro h k he
    have hsumh := (mem_finsuppAntidiag.mp (hE h.property)).1
    have hsumk := (mem_finsuppAntidiag.mp (hE k.property)).1
    have hval (i : Fin r) : h.val i.succ = k.val i.succ :=
      congrArg Fin.val (congrFun he i)
    have hnroot : (∑ i : Fin r, h.val i.succ) = ∑ i : Fin r, k.val i.succ :=
      Finset.sum_congr rfl (fun i _ => hval i)
    rw [Fin.sum_univ_succ] at hsumh hsumk
    apply Subtype.ext
    ext i
    refine Fin.cases ?_ hval i
    omega⟩
  refine ⟨E.attach.map e, ?_⟩
  rw [Finset.sum_map]
  exact (Finset.sum_attach E (fun h => f (fun i => h i.succ))).symm

set_option maxHeartbeats 1000000 in
private theorem shape_histogram_bound
    (hg : 2 ≤ g) (hn : 2 ≤ n)
    (A : ℝ) (hAa : ∀ i, A ≤ a i) (q : RootedCutShape r)
    (d : ℕ) (c : Fin r → ℕ) (hd : 1 ≤ d) (hdr : d ≤ r) (hc : ∑ i, c i = r-d)
    (hdq : shapeDegree q 0 = d) (hcq : ∀ i, shapeDegree q i.succ = c i+1)
    (hshift : ∀ p : CapRemainderCatalog T g n r a b,
      shiftedRatio P g n ((∑ i : Fin r, cutCuspHistogram (capRemainderCode T (by omega) p).2 i.succ) -
        shapeDegree (capRemainderCode T (by omega) p).1 0) ≤ 2)
    (B : ℝ)
    (hsum : ∀ S : Finset (Fin r → Fin (n+1)), (∑ j ∈ S, ∏ i : Fin r,
        planarVertexWindowWeight P (c i) (j i : ℕ) (primitiveSaddleX g n) A) ≤ B) :
    (∑ h ∈ finsuppAntidiag Finset.univ n, capHistogramTerm T
      (n := n) (a := a) (b := b) (by omega : 1 ≤ g) q h) ≤
      (2 * (n : ℝ)^d / (physicalP^r * (primitiveSaddleX g n)^d)) * B := by
  let U := finsuppAntidiag (Finset.univ : Finset (Fin (r+1))) n
  let E := U.filter (actualRemainderHistogram T (n := n) (a := a) (b := b) (by omega : 1 ≤ g) q)
  let x := primitiveSaddleX g n
  let W := 2 * (n : ℝ)^d / (physicalP^r * x^d)
  let f (j : Fin r → ℕ) := ∏ i, planarVertexWindowWeight P (c i) (j i) x A
  have hW : 0 ≤ W := by
    have hx := (general_planar_saddle_mem g n (by omega) hn).1
    unfold W physicalP x
    positivity
  have hterm (h : Fin (r+1) →₀ ℕ) (hh : h ∈ E) :
      capHistogramTerm T (n := n) (a := a) (b := b) (by omega : 1 ≤ g) q h ≤
      W * f (fun i => h i.succ) := by
    have hN := (mem_finsuppAntidiag.mp (mem_filter.mp hh).1).1
    have ha := (mem_filter.mp hh).2
    obtain ⟨p, hq, hh'⟩ := ha
    have hvol := cap_remainder_cusp_data T (by omega) p A hAa
    have hsh := hshift p
    dsimp only at hvol
    rw [hq, hh', hdq] at hsh
    rw [hq, hh'] at hvol
    have hK : h 0 + (∑ i : Fin r, h i.succ) = n := by
      simpa only [Fin.sum_univ_succ] using hN
    have hst (i : Fin r) : 3 ≤ h i.succ + c i + 1 := by
      have hp := hvol.2.2.1 i
      rw [hcq i] at hp
      omega
    have hmark (i : Fin r) (hi : c i = 0) : A ≤ denseEpsilon g n * ((h i.succ : ℝ)-1) :=
      hvol.2.2.2 i (by rw [hcq i, hi])
    have hV := cap_nonstar_histogram_normalization_le P g n r d hg hn hd hdr c hc
      (fun v => h v) (∑ i : Fin r, h i.succ) rfl hK hst A hmark hsh
    unfold capHistogramTerm
    rw [if_pos (show actualRemainderHistogram T (n := n) (a := a) (b := b)
      (by omega : 1 ≤ g) q h from ⟨p,hq,hh'⟩)]
    simpa only [nonstarHistogramVolume, hdq, hcq, Nat.add_assoc, W, f, x, mul_div_assoc]
      using hV
  calc
    _ = ∑ h ∈ E, capHistogramTerm T (n := n) (a := a) (b := b) (by omega : 1 ≤ g) q h := by
      symm
      unfold E
      rw [Finset.sum_filter]
      apply sum_congr rfl
      intro h _
      simp only [capHistogramTerm]
      split_ifs <;> simp
    _ ≤ ∑ h ∈ E, W * f (fun i => h i.succ) := sum_le_sum hterm
    _ = W * (∑ h ∈ E, f (fun i => h i.succ)) := (Finset.mul_sum ..).symm
    _ ≤ W * B := by
      obtain ⟨S, hS⟩ := histogram_remove_root n r E
        (show E ⊆ finsuppAntidiag Finset.univ n from filter_subset _ _) f
      rw [hS]
      exact mul_le_mul_of_nonneg_left (hsum S) hW

private def shapeNonstarBoundedFactor (ng : ℕ → ℕ) (r d : ℕ) (W M C : ℝ) (g : ℕ) : ℝ :=
  let L := W*M / (denseEpsilon g (ng g) * denseS P g (ng g))
  Real.exp ((r : ℝ)*L) * ((W*M)^(2*r) / (2:ℝ)^r) *
    (2*C / (physicalP^r * (primitiveSaddleX g (ng g))^d))

private def shapeNonstarDensePrefactor (ng : ℕ → ℕ) (r d g : ℕ) : ℝ :=
  (ng g : ℝ)^d / (denseS P g (ng g))^(2*r) *
    (denseEpsilon g (ng g))^(-(2*(r:ℝ) - 3/2*(d:ℝ)))

private theorem shape_nonstar_scale_factorization
    (ng : ℕ → ℕ) (hn : DenseGrowth ng) (r d : ℕ) (W M C : ℝ) :
    let L := fun g => W*M / (denseEpsilon g (ng g) * denseS P g (ng g))
    (fun g => shapeNonstarBoundedFactor (P := P) ng r d W M C g *
      shapeNonstarDensePrefactor (P := P) ng r d g) =ᶠ[atTop]
    (fun g => (Real.exp ((r : ℝ)*L g) * ((L g)^2/2)^r) *
      ((2 * (ng g : ℝ)^d / (physicalP^r * (primitiveSaddleX g (ng g))^d)) *
        (C * (denseEpsilon g (ng g))^((3/2 : ℝ)*(d:ℝ))))) := by
  intro L
  filter_upwards [eventually_ge_atTop (1:ℕ), (dense_cusps_tendsto ng hn).eventually_ge_atTop 2] with
    g hg hng
  obtain ⟨_, he, _, _, hS⟩ := dense_parameters_positive P g (ng g) hg hng
  let e := denseEpsilon g (ng g)
  let S := denseS P g (ng g)
  have hp : e ^ (-(2*(r:ℝ)-3/2*(d:ℝ))) =
      (e ^ (2*r))⁻¹ * e^((3/2:ℝ)*(d:ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg he.le, ← Real.rpow_add he]
    push_cast
    congr 1
    ring
  have hLpow : ((L g)^2/2)^r = (W*M)^(2*r)/(2:ℝ)^r * (e^(2*r))⁻¹ * (S^(2*r))⁻¹ := by
    calc
      _ = (L g)^(2*r)/(2:ℝ)^r := by rw [div_pow, pow_mul]
      _ = _ := by
        change (W*M/(e*S))^(2*r)/(2:ℝ)^r = _
        rw [div_pow, mul_pow e S]
        simp only [div_eq_mul_inv, mul_inv]
        ring
  dsimp only [shapeNonstarBoundedFactor, shapeNonstarDensePrefactor]
  rw [hp, hLpow]
  ring

private theorem shape_nonstar_bounded_factor_converges (ng : ℕ → ℕ)
    (hn : DenseGrowth ng)
    (hsub : Tendsto (fun g => (ng g : ℝ) / (g : ℝ)^3) atTop (𝓝 0))
    (r d : ℕ) (W M C : ℝ) :
    Tendsto (shapeNonstarBoundedFactor (P := P) ng r d W M C) atTop
      (𝓝 (Real.exp ((r:ℝ)*0) * ((W*M)^(2*r)/(2:ℝ)^r) *
        (2*C / (physicalP^r * xCritical^d)))) := by
  have hL := subcubic_physical_waist_zero P ng hn hsub W M
  have hx := tendsto_nhdsWithin_iff.mp (dense_saddle_tendsto_left ng hn) |>.1
  have hD : physicalP^r * xCritical^d ≠ 0 := by
    have hx := Analysis.xCritical_pos_parameter
    unfold physicalP
    positivity
  exact (((hL.const_mul (r:ℝ)).rexp).mul_const _).mul
    (tendsto_const_nhds.div ((hx.pow _).const_mul _) hD)

private theorem shape_nonstar_scale_le_eta_power
    (ng : ℕ → ℕ) (hn : DenseGrowth ng)
    (hsub : Tendsto (fun g => (ng g : ℝ) / (g : ℝ)^3) atTop (𝓝 0))
    (r d : ℕ) (hd : d ≤ r) (W M C : ℝ) :
    let L := fun g => W*M / (denseEpsilon g (ng g) * denseS P g (ng g))
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ g in atTop,
      (Real.exp ((r : ℝ)*L g) * ((L g)^2/2)^r) *
        ((2 * (ng g : ℝ)^d / (physicalP^r * (primitiveSaddleX g (ng g))^d)) *
          (C * (denseEpsilon g (ng g))^((3/2 : ℝ)*(d:ℝ)))) ≤
        B * (denseEta g (ng g))^(r-d) := by
  intro L
  let a := Real.exp ((r:ℝ)*0) * ((W*M)^(2*r)/(2:ℝ)^r) *
    (2*C / (physicalP^r * xCritical^d))
  have hA : Tendsto (shapeNonstarBoundedFactor (P := P) ng r d W M C) atTop (𝓝 a) :=
    shape_nonstar_bounded_factor_converges ng hn hsub r d W M C
  obtain ⟨B,hB,hPrefactor⟩ := dense_nonstar_prefactor_le_eta_power P ng hn r d hd
  have ha : 0 < max 1 (a + 1) := zero_lt_one.trans_le (le_max_left _ _)
  have hAe := hA.eventually_lt_const (lt_of_lt_of_le (lt_add_of_pos_right a zero_lt_one)
    (le_max_right 1 (a+1)))
  refine ⟨max 1 (a+1) * B,mul_pos ha hB,?_⟩
  filter_upwards [shape_nonstar_scale_factorization (P := P) ng hn r d W M C,
    hPrefactor,hAe,eventually_ge_atTop (1:ℕ),
    (dense_cusps_tendsto ng hn).eventually_ge_atTop 2] with g he hP hA hg hn₂
  obtain ⟨_,heps,_,_,hS⟩ := dense_parameters_positive P g (ng g) hg hn₂
  have hP₀ : 0 ≤ shapeNonstarDensePrefactor (P := P) ng r d g := by
    unfold shapeNonstarDensePrefactor
    positivity
  rw [←he]
  exact (mul_le_mul hA.le hP hP₀ ha.le).trans_eq (by ring)


theorem cap_mark_total_bound (hg : 1 ≤ g) (hn : 2 ≤ n)
    (M : ℝ) (hM : ∀ i, b i ≤ M) (j : CapStarAllocation g n r a b) :
    (((∑ i, ((j i).val+2)) : ℕ) : ℝ) ≤ (r:ℝ)*(M+1)/denseEpsilon g n := by
  have hx := general_planar_saddle_mem g n hg hn
  have he : 0 < denseEpsilon g n := by
    unfold denseEpsilon
    exact sub_pos.mpr ((div_lt_one Analysis.xCritical_pos_parameter).mpr hx.2)
  have he₁ : denseEpsilon g n ≤ 1 := by
    unfold denseEpsilon
    linarith [div_nonneg hx.1.le Analysis.xCritical_pos_parameter.le]
  have hi (i : Fin r) : (((j i).val+2 : ℕ) : ℝ) ≤ (M+1)/denseEpsilon g n := by
    have h := (valid_cap_mark j i).2.trans (hM i)
    unfold capMark at h
    apply (le_div_iff₀ he).2
    nlinarith only [h, he₁]
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _ : Fin r, (M+1)/denseEpsilon g n := sum_le_sum (fun i _ => hi i)
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]

private theorem cap_nonstar_shifted_ratio_eventually_le
    (ng : ℕ → ℕ) (hn : DenseGrowth ng) (r : ℕ)
    (M A : ℝ) :
    ∀ᶠ g in atTop, ∀ (a b : Fin r → ℝ),
      (∀ i, b i ≤ M) → (∀ i, A ≤ a i) →
      ∀ (hg : 1 ≤ g) (p : CapRemainderCatalog T g (ng g) r a b),
      shiftedRatio P g (ng g)
        ((∑ i : Fin r, cutCuspHistogram (capRemainderCode T hg p).2 i.succ) -
          shapeDegree (capRemainderCode T hg p).1 0) ≤ 2 := by
  let K := (r:ℝ)*(M+1)
  have hwindow := dense_window_data ng hn K
  have hshiftwin := dense_shifts_uniform P ng hn K 1 zero_lt_one
  filter_upwards [hwindow, hshiftwin] with g hdata hshift
  intro a b hMb hAa hg p
  let N := ∑ i : Fin r, cutCuspHistogram (capRemainderCode T hg p).2 i.succ
  let d := shapeDegree (capRemainderCode T hg p).1 0
  have hbound := (cap_remainder_cusp_data T hg p A hAa).2.1
  have hsum := cap_mark_total_bound hg hdata.2.1 M hMb p.1
  have hNK : ((N-d : ℕ):ℝ) ≤ K/denseEpsilon g (ng g) := by
    apply le_trans _ hsum
    exact_mod_cast (Nat.sub_le _ _).trans hbound
  have h := (abs_le.mp (hshift (N-d) hNK)).2
  linarith

theorem cap_compact_score_box_subset (hg : 1 ≤ g) (hn : 2 ≤ n)
    (s t a b : Fin r → ℝ) (W M : ℝ) (hW : 0 ≤ W)
    (hs : ∀ i, 0 ≤ s i) (hWT : ∀ i, t i ≤ W) (hMb : ∀ i, b i ≤ M) :
    let L := W*M / (denseEpsilon g n * denseS P g n)
    ∀ (j : CapStarAllocation g n r a b) i,
      capStarScoreWindow P g n r (fun l => (j l).val) s t i ⊆ Icc 0 L := by
  intro L j i
  obtain ⟨_,he,_,_,hS⟩ := dense_parameters_positive P g n hg hn
  intro y hy
  let k := (j i).val+2
  have hk : (1 : ℝ) ≤ k := by
    unfold k
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) ((j i).val)]
  have hm : capMark g n k ≤ M := (valid_cap_mark j i).2.trans (hMb i)
  have hmark₀ : 0 ≤ capMark g n k := mul_nonneg he.le (sub_nonneg.mpr hk)
  have hl : 0 ≤ capScoreRadius P g n k (s i) :=
    div_nonneg (mul_nonneg (hs i) (sub_nonneg.mpr hk)) hS.le
  have hright : capScoreRadius P g n k (t i) =
      t i * capMark g n k / (denseEpsilon g n * denseS P g n) := by
    unfold capScoreRadius capMark
    field_simp [he.ne', hS.ne']
  change y ∈ Ioc (capScoreRadius P g n k (s i)) (capScoreRadius P g n k (t i)) at hy
  refine ⟨hl.trans hy.1.le, hy.2.trans ?_⟩
  rw [hright]
  exact div_le_div_of_nonneg_right
    (mul_le_mul (hWT i) hm hmark₀ hW) (mul_nonneg he.le hS.le)

set_option maxHeartbeats 2400000 in
/-- The contribution of one actual rooted nonstar cut shape in P.1
    has rate `η^(r-d)` for a fixed compact mark window, where `d` is the
    degree of its genus-`g` vertex. Shape selection retains the same
    labelled original WP orbits and physical score intervals. -/
theorem cap_remainder_shape_moment_uniform_le_eta_power (ng : ℕ → ℕ) (hn : DenseGrowth ng)
    (hsub : Tendsto (fun g => (ng g:ℝ)/(g:ℝ)^3) atTop (𝓝 0))
    (r : ℕ) (q : RootedCutShape r)
    (W M A : ℝ) (hW : 0 ≤ W) (hM : 0 ≤ M) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ g in atTop, ∀ (hg : 1 ≤ g) (s t a b : Fin r → ℝ),
      (∀ i, 0 ≤ s i) → (∀ i, t i ≤ W) → (∀ i, b i ≤ M) → (∀ i, A ≤ a i) →
      (∑ p ∈ (Finset.univ : Finset (CapRemainderCatalog T g (ng g) r a b)).filter
        (fun p => (capRemainderCode T hg p).1 = q),
        generalPlanarRemainderMomentTerm T p.2
          (capStarScoreWindow P g (ng g) r (fun i => (p.1 i).val) s t)) ≤
        B * (denseEta g (ng g))^(r - shapeDegree q 0) := by
  let d := shapeDegree q 0
  let c := fun i : Fin r => shapeDegree q i.succ - 1
  let L (g : ℕ) := W*M / (denseEpsilon g (ng g) * denseS P g (ng g))
  by_cases hq : 1 ≤ d ∧ d < r ∧ (∀ i : Fin r, 1 ≤ shapeDegree q i.succ) ∧ (∑ i, c i) = r-d
  · obtain ⟨D, _, hdlocal⟩ := dense_nonstar_histogram_sum_bound P A hA r d hq.2.1.le c hq.2.2.2
    have hLocal := (dense_saddle_tendsto_left ng hn).eventually hdlocal
    have hShift := cap_nonstar_shifted_ratio_eventually_le T ng hn r M A
    obtain ⟨B,hB,hScale⟩ := shape_nonstar_scale_le_eta_power (P := P) ng hn hsub r d hq.2.1.le W M D
    refine ⟨B,hB,?_⟩
    filter_upwards [eventually_ge_atTop (2:ℕ),(dense_cusps_tendsto ng hn).eventually_ge_atTop 2,
      hLocal,hShift,hScale] with g hg hn₂ hLocal hShift hScale
    intro hg₁ s t a b hs hWT hMb hAa
    have hL₀ : 0 ≤ L g := by
      obtain ⟨_,he,_,_,hS⟩ := dense_parameters_positive P g (ng g) hg₁ hn₂
      exact div_nonneg (mul_nonneg hW hM) (mul_nonneg he.le hS.le)
    have hbox := cap_compact_score_box_subset (P := P) hg₁ hn₂ s t
      a b W M hW hs hWT hMb
    have hUpper := cap_remainder_selected_shapes_histogram_upper T hg hn₂ s t
      a b (L g) hL₀ hbox {q}
    simp only [Finset.mem_singleton, Finset.sum_singleton] at hUpper
    have hdeg (i : Fin r) : shapeDegree q i.succ = c i + 1 :=
      (Nat.sub_add_cancel (hq.2.2.1 i)).symm
    have hHist := shape_histogram_bound T hg hn₂ A hAa q d c hq.1 hq.2.1.le hq.2.2.2
      rfl hdeg (hShift a b hMb hAa hg₁) (D * (denseEpsilon g (ng g))^((3/2:ℝ)*(d:ℝ))) (hLocal (ng g))
    have hU₀ : 0 ≤ Real.exp ((r:ℝ)*L g) * ((L g)^2/2)^r := by positivity
    exact hUpper.trans ((mul_le_mul_of_nonneg_left hHist hU₀).trans hScale)
  · refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℕ),(dense_cusps_tendsto ng hn).eventually_ge_atTop 2]
      with g hg hn₂
    intro hg₁ s t a b _ _ _ _
    have hEmpty : ((Finset.univ : Finset (CapRemainderCatalog T g (ng g) r a b)).filter
        (fun p => (capRemainderCode T hg₁ p).1 = q)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have he := (Finset.mem_filter.mp hp).2
      have hShape := cap_remainder_degree_data T hg₁ p
      dsimp only at hShape
      rw [he] at hShape
      exact hq hShape
    rw [hEmpty,Finset.sum_empty]
    have he := (dense_parameters_positive P g (ng g) hg hn₂).2.1
    rw [one_mul, denseEta]
    exact pow_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg he.le _))) _

/-- The same rate applied to a sequence of moving rectangles. -/
theorem cap_remainder_shape_moment_le_eta_power (ng : ℕ → ℕ) (hn : DenseGrowth ng)
    (hsub : Tendsto (fun g => (ng g:ℝ)/(g:ℝ)^3) atTop (𝓝 0))
    (r : ℕ) (q : RootedCutShape r)
    (s t a b : ℕ → Fin r → ℝ) (W M A : ℝ)
    (hW : 0 ≤ W) (hM : 0 ≤ M) (hA : 0 < A)
    (hs : ∀ g i, 0 ≤ s g i) (hWT : ∀ g i, t g i ≤ W)
    (hMb : ∀ g i, b g i ≤ M) (hAa : ∀ g i, A ≤ a g i) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ g in atTop, ∀ (hg : 1 ≤ g),
      (∑ p ∈ (Finset.univ : Finset (CapRemainderCatalog T g (ng g) r (a g) (b g))).filter
        (fun p => (capRemainderCode T hg p).1 = q),
        generalPlanarRemainderMomentTerm T p.2
          (capStarScoreWindow P g (ng g) r (fun i => (p.1 i).val) (s g) (t g))) ≤
        B * (denseEta g (ng g))^(r - shapeDegree q 0) := by
  obtain ⟨B,hB,hRate⟩ := cap_remainder_shape_moment_uniform_le_eta_power T ng hn hsub
    r q W M A hW hM hA
  refine ⟨B,hB,?_⟩
  filter_upwards [hRate] with g hRate
  exact fun hg => hRate hg (s g) (t g) (a g) (b g) (hs g) (hWT g) (hMb g) (hAa g)

set_option maxHeartbeats 2000000 in
/-- A finite set of rooted shapes controls every compact marked rectangle.
    The same constant and eventual window apply to all rectangle endpoints
    between the prescribed score and mark bounds. -/
theorem remainderCapRectangleMoment_uniform_le_eta (C : CollarGeometry G H T)
    (MI : MirzakhaniIntegration G H T) (ng : ℕ → ℕ) (hn : DenseGrowth ng)
    (hsub : Tendsto (fun g => (ng g:ℝ)/(g:ℝ)^3) atTop (𝓝 0)) (r : ℕ)
    (W M A : ℝ) (hW : 0 ≤ W) (hM : 0 ≤ M) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ g in atTop, ∀ (s t a b : Fin r → ℝ),
      (∀ i, 0 ≤ s i) → (∀ i, t i ≤ W) → (∀ i, b i ≤ M) → (∀ i, A ≤ a i) →
      remainderCapRectangleMoment H T g (ng g) r s t a b ≤ B * denseEta g (ng g) := by
  choose B hB hRates using fun q => cap_remainder_shape_moment_uniform_le_eta_power T ng hn hsub
    r q W M A hW hM hA
  have hB₀ : 0 ≤ ∑ q : RootedCutShape r, B q := Finset.sum_nonneg (fun q _ => (hB q).le)
  refine ⟨1 + ∑ q, B q,by linarith,?_⟩
  let L (g : ℕ) := W*M / (denseEpsilon g (ng g) * denseS P g (ng g))
  have hL := subcubic_physical_waist_zero P ng hn hsub W M
  have hEta := subcubic_denseEta_tendsto_zero P ng hn hsub
  have hcoll : 0 < 2*Real.arsinh 1 :=
    mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr zero_lt_one)
  have hwindow := dense_window_data ng hn ((r:ℝ)*(M+1))
  filter_upwards [Filter.eventually_all.mpr hRates, eventually_ge_atTop (2:ℕ), hwindow,
    hEta.eventually_lt_const zero_lt_one, hL.eventually_lt_const hcoll]
    with g hAll hg hwindow hEta hL
  obtain ⟨hg₁,hn₂,_,_,hK⟩ := hwindow
  intro s t a b hs hWT hMb hAa
  obtain ⟨_,he,_,_,hS⟩ := dense_parameters_positive P g (ng g) hg₁ hn₂
  have hL₀ : 0 ≤ L g := div_nonneg (mul_nonneg hW hM) (mul_nonneg he.le hS.le)
  have hη : 0 ≤ denseEta g (ng g) :=
    inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg he.le _))
  have hN (j : CapStarAllocation g (ng g) r a b) : (∑ i, ((j i).val+2)) < ng g := by
    have h := hK (∑ i, ((j i).val+2)) (cap_mark_total_bound hg₁ hn₂ M hMb j)
    omega
  have hbox := cap_compact_score_box_subset (P := P) hg₁ hn₂ s t a b W M hW hs hWT hMb
  rw [remainderCapRectangleMoment_eq_shape_sum T C MI hg s t a b (L g) hL₀ hL hN hbox]
  calc
    _ ≤ ∑ q, B q * denseEta g (ng g) := by
      apply Finset.sum_le_sum
      intro q _
      by_cases hq : shapeDegree q 0 < r
      · have hp : (denseEta g (ng g))^(r - shapeDegree q 0) ≤ denseEta g (ng g) := by
          simpa only [pow_one] using pow_le_pow_of_le_one hη hEta.le
            (show 1 ≤ r - shapeDegree q 0 by omega)
        exact (hAll q hg₁ s t a b hs hWT hMb hAa).trans (mul_le_mul_of_nonneg_left hp (hB q).le)
      · have hEmpty : ((Finset.univ : Finset (CapRemainderCatalog T g (ng g) r a b)).filter
            (fun p => (capRemainderCode T hg₁ p).1 = q)) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro p hp
          have hpq := (Finset.mem_filter.mp hp).2
          have hShape := (cap_remainder_degree_data T hg₁ p).2.1
          rw [hpq] at hShape
          exact hq hShape
        rw [hEmpty,Finset.sum_empty]
        exact mul_nonneg (hB q).le hη
    _ = (∑ q, B q) * denseEta g (ng g) := (Finset.sum_mul ..).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hη
      linarith

/-- The original WP nonstar contribution tends to zero for every
fixed number of score windows and moving compact positive mark types. -/
theorem remainderCapRectangleMoment_varying_windows_tendsto_zero (C : CollarGeometry G H T)
    (MI : MirzakhaniIntegration G H T) (ng : ℕ → ℕ) (hn : DenseGrowth ng)
    (hsub : Tendsto (fun g => (ng g : ℝ) / (g : ℝ)^3) atTop (𝓝 0)) (r : ℕ)
    (s t a b : ℕ → Fin r → ℝ) (W M A : ℝ) (hW : 0 ≤ W) (hM : 0 ≤ M) (hA : 0 < A)
    (hs : ∀ g i, 0 ≤ s g i) (hWT : ∀ g i, t g i ≤ W)
    (hMb : ∀ g i, b g i ≤ M) (hAa : ∀ g i, A ≤ a g i) :
    Tendsto (fun g => remainderCapRectangleMoment H T g (ng g) r (s g) (t g) (a g) (b g))
      atTop (𝓝 0) := by
  obtain ⟨B,_,hRate⟩ := remainderCapRectangleMoment_uniform_le_eta T C MI ng hn hsub
    r W M A hW hM hA
  have h := (subcubic_denseEta_tendsto_zero P ng hn hsub).const_mul B
  rw [mul_zero] at h
  apply squeeze_zero' (Eventually.of_forall (fun g =>
    Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => ENNReal.toReal_nonneg)))) ?_ h
  filter_upwards [hRate] with g hRate
  exact hRate (s g) (t g) (a g) (b g) (hs g) (hWT g) (hMb g) (hAa g)

/-- The fixed-window form used by the factorial-moment convergence. -/
theorem remainderCapRectangleMoment_tendsto_zero (C : CollarGeometry G H T)
    (MI : MirzakhaniIntegration G H T) (ng : ℕ → ℕ) (hn : DenseGrowth ng)
    (hsub : Tendsto (fun g => (ng g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0)) (r : ℕ)
    (s t a b : Fin r → ℝ) (W M A : ℝ) (hW : 0 ≤ W) (hM : 0 ≤ M) (hA : 0 < A)
    (hs : ∀ i, 0 ≤ s i) (_hst : ∀ i, s i ≤ t i)
    (hWT : ∀ i, t i ≤ W) (hMb : ∀ i, b i ≤ M) (hAa : ∀ i, A ≤ a i) :
    Tendsto (fun g => remainderCapRectangleMoment H T g (ng g) r s t a b) atTop (𝓝 0) :=
  remainderCapRectangleMoment_varying_windows_tendsto_zero T C MI ng hn hsub r
    (fun _ => s) (fun _ => t) (fun _ => a) (fun _ => b) W M A hW hM hA
    (fun _ => hs) (fun _ => hWT) (fun _ => hMb) (fun _ => hAa)

/-- All score windows in the fixed bounded range and all mark windows
between the same positive cutoffs satisfy the same eventual bound. -/
theorem remainderCapRectangleMoment_uniform_eventually_le (C : CollarGeometry G H T)
    (MI : MirzakhaniIntegration G H T) (ng : ℕ → ℕ) (hn : DenseGrowth ng)
    (hsub : Tendsto (fun g => (ng g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0)) (r : ℕ)
    (W M A : ℝ) (hW : 0 ≤ W) (hM : 0 ≤ M) (hA : 0 < A) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ g in atTop, ∀ (s t a b : Fin r → ℝ), (∀ i, 0 ≤ s i) → (∀ i, t i ≤ W) →
      (∀ i, b i ≤ M) → (∀ i, A ≤ a i) →
        remainderCapRectangleMoment H T g (ng g) r s t a b ≤ δ := by
  obtain ⟨B,_,hRate⟩ := remainderCapRectangleMoment_uniform_le_eta T C MI ng hn hsub
    r W M A hW hM hA
  have h := (subcubic_denseEta_tendsto_zero P ng hn hsub).const_mul B
  rw [mul_zero] at h
  filter_upwards [hRate,h.eventually_lt_const hδ] with g hRate hδ
  intro s t a b hs hWT hMb hAa
  exact (hRate s t a b hs hWT hMb hAa).trans hδ.le

end WP.V5.DenseAllrCutCode
