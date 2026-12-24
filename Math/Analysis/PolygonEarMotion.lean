import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Segment
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Module.Basic

/-! Embedded affine motion of a clean planar ear on a fixed fine parameter grid. -/

section

/-! At a corner of an embedded polygonal arc the two oriented velocities
have one positive linear projection. A nondegenerate triangular tip
can use the same written normalized velocity on both sides. -/

noncomputable section
set_option autoImplicit false

open Set

namespace WP.Spectral.RelativeGeodesic

def cornerDet (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

/-- Noncollinear oriented secants admit the same positive first
coordinate per unit of their literal parameter. -/
theorem exists_normalized_corner_projection {u v : ℂ} (h : cornerDet u v ≠ 0) :
    ∃ L : ℂ →L[ℝ] ℝ, L u = 1 ∧ L v = 1 := by
  let α := (v.im - u.im) / cornerDet u v
  let β := (u.re - v.re) / cornerDet u v
  let L : ℂ →L[ℝ] ℝ := α • Complex.reCLM + β • Complex.imCLM
  have hL (z : ℂ) : L z = α * z.re + β * z.im := by simp [L, smul_eq_mul]
  refine ⟨L, ?_, ?_⟩
  · rw [hL]
    dsimp only [α, β]
    field_simp
    dsimp [cornerDet]
    ring
  · rw [hL]
    dsimp only [α, β]
    field_simp
    dsimp [cornerDet]
    ring

/-- Positive linear coordinates exist for any two nonzero planar
velocities that do not reverse at their meeting point. -/
theorem exists_positive_corner_projection {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hNoReverse : ∀ s t : ℝ, 0 < s → 0 < t → s • u + t • v ≠ 0) :
    ∃ L : ℂ →L[ℝ] ℝ, 0 < L u ∧ 0 < L v := by
  by_cases hDet : cornerDet u v = 0
  · have hPos (c : ℝ) (h : v = c • u) : 0 < c := by
      rcases lt_trichotomy c 0 with hn | h0 | hp
      · exact False.elim (hNoReverse (-c) 1 (neg_pos.mpr hn) zero_lt_one (by rw [h]; module))
      · exact False.elim (hv (h.trans (by simp [h0])))
      · exact hp
    have hEq : u.re ≠ 0 ∨ u.im ≠ 0 := by
      by_contra! hn
      exact hu (Complex.ext (by simpa using hn.1) (by simpa using hn.2))
    have hDet' : u.re * v.im = u.im * v.re := sub_eq_zero.mp hDet
    rcases hEq with hRe | hIm
    · let c := v.re / u.re
      have he : v = c • u := by
        apply Complex.ext
        · change Complex.reCLM v = Complex.reCLM (c • u)
          rw [map_smul, smul_eq_mul]
          change v.re = c * u.re
          dsimp [c]
          field_simp
        · change Complex.imCLM v = Complex.imCLM (c • u)
          rw [map_smul, smul_eq_mul]
          change v.im = c * u.im
          dsimp [c]
          field_simp
          nlinarith
      let L : ℂ →L[ℝ] ℝ := u.re • Complex.reCLM
      have hLu : 0 < L u := by
        change 0 < u.re * u.re
        exact mul_self_pos.mpr hRe
      refine ⟨L, hLu, ?_⟩
      rw [he, map_smul, smul_eq_mul]
      exact mul_pos (hPos c he) hLu
    · let c := v.im / u.im
      have he : v = c • u := by
        apply Complex.ext
        · change Complex.reCLM v = Complex.reCLM (c • u)
          rw [map_smul, smul_eq_mul]
          change v.re = c * u.re
          dsimp [c]
          field_simp
          nlinarith
        · change Complex.imCLM v = Complex.imCLM (c • u)
          rw [map_smul, smul_eq_mul]
          change v.im = c * u.im
          dsimp [c]
          field_simp
      let L : ℂ →L[ℝ] ℝ := u.im • Complex.imCLM
      have hLu : 0 < L u := by
        change 0 < u.im * u.im
        exact mul_self_pos.mpr hIm
      refine ⟨L, hLu, ?_⟩
      rw [he, map_smul, smul_eq_mul]
      exact mul_pos (hPos c he) hLu
  · obtain ⟨L, hLu, hLv⟩ := exists_normalized_corner_projection hDet
    exact ⟨L, hLu.symm ▸ zero_lt_one, hLv.symm ▸ zero_lt_one⟩

/-- Both slope vectors of a simple original polygon arc admit the
same positive projection, including a straight continuation. -/
theorem exists_positive_projection_of_embedded_two_affine_edges
    (p : ℝ → ℂ) {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (hInj : InjOn p (Icc a c)) (w u v : ℂ)
    (hLeft : ∀ x ∈ Icc a b, p x = w + (x - b) • u)
    (hRight : ∀ x ∈ Icc b c, p x = w + (x - b) • v) :
    ∃ L : ℂ →L[ℝ] ℝ, 0 < L u ∧ 0 < L v := by
  have hA := hLeft a ⟨le_rfl, hab.le⟩
  have hB := hLeft b ⟨hab.le, le_rfl⟩
  have hC := hRight c ⟨hbc.le, le_rfl⟩
  rw [sub_self, zero_smul, add_zero] at hB
  have hu : u ≠ 0 := by
    intro h
    rw [h, smul_zero, add_zero] at hA
    exact hab.ne (hInj ⟨le_rfl, hab.le.trans hbc.le⟩ ⟨hab.le, hbc.le⟩ (hA.trans hB.symm))
  have hv : v ≠ 0 := by
    intro h
    rw [h, smul_zero, add_zero] at hC
    exact hbc.ne (hInj ⟨hab.le, hbc.le⟩ ⟨hab.le.trans hbc.le, le_rfl⟩ (hB.trans hC.symm))
  apply exists_positive_corner_projection hu hv
  intro s t hs ht h
  let ε := min ((b - a) / s) ((c - b) / t)
  have hε : 0 < ε := lt_min (div_pos (sub_pos.mpr hab) hs) (div_pos (sub_pos.mpr hbc) ht)
  have hL : ε * s ≤ b - a := (le_div_iff₀ hs).mp (min_le_left _ _)
  have hR : ε * t ≤ c - b := (le_div_iff₀ ht).mp (min_le_right _ _)
  have hLS : 0 < ε * s := mul_pos hε hs
  have hRS : 0 < ε * t := mul_pos hε ht
  let x := b - ε * s
  let y := b + ε * t
  have hx : x ∈ Icc a b := ⟨by dsimp only [x]; linarith, by dsimp only [x]; linarith⟩
  have hy : y ∈ Icc b c := ⟨by dsimp only [y]; linarith, by dsimp only [y]; linarith⟩
  have hxy : x < y := by dsimp only [x, y]; linarith
  have he : p x = p y := by
    rw [hLeft x hx, hRight y hy,
      show x - b = -(ε * s) by dsimp only [x]; ring,
      show y - b = ε * t by dsimp only [y]; ring,
      neg_smul]
    have he' : (ε * s) • u + (ε * t) • v = 0 := by
      rw [← smul_smul, ← smul_smul, ← smul_add, h, smul_zero]
    rw [eq_neg_of_add_eq_zero_left he', neg_neg]
  exact hxy.ne (hInj ⟨hx.1, hx.2.trans hbc.le⟩ ⟨hab.le.trans hy.1, hy.2⟩ he)


end WP.Spectral.RelativeGeodesic

end

section

/-! A nondegenerate ear of an embedded polygon contracts to its actual
base segment with the original time coordinate. No other point of the
polygon is moved. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Function Set

namespace WP.Spectral.RelativeGeodesic

private def earTent (a b c x : ℝ) : ℝ :=
  max 0 (min ((x - a) / (b - a)) ((c - x) / (c - b)))

private theorem earTent_left {a b c x : ℝ} (hab : a < b) (hbc : b < c)
    (hx : x ∈ Icc a b) : earTent a b c x = (x - a) / (b - a) := by
  have hLeft : (x - a) / (b - a) ≤ 1 :=
    (div_le_iff₀ (sub_pos.mpr hab)).mpr (by linarith [hx.2])
  have hRight : 1 ≤ (c - x) / (c - b) :=
    (le_div_iff₀ (sub_pos.mpr hbc)).mpr (by linarith [hx.2])
  rw [earTent, min_eq_left (hLeft.trans hRight),
    max_eq_right (div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hab).le)]

private theorem earTent_right {a b c x : ℝ} (hab : a < b) (hbc : b < c)
    (hx : x ∈ Icc b c) : earTent a b c x = (c - x) / (c - b) := by
  have hLeft : 1 ≤ (x - a) / (b - a) :=
    (le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith [hx.1])
  have hRight : (c - x) / (c - b) ≤ 1 :=
    (div_le_iff₀ (sub_pos.mpr hbc)).mpr (by linarith [hx.1])
  rw [earTent, min_eq_right (hRight.trans hLeft),
    max_eq_right (div_nonneg (sub_nonneg.mpr hx.2) (sub_pos.mpr hbc).le)]

private theorem earTent_off {a b c x : ℝ} (hab : a < b) (hbc : b < c)
    (hx : x ∉ Icc a c) : earTent a b c x = 0 := by
  have h : x ≤ a ∨ c ≤ x := by
    rcases lt_or_ge x a with ha | ha
    · exact Or.inl ha.le
    · exact Or.inr (le_of_lt (lt_of_not_ge fun h => hx ⟨ha, h⟩))
  apply max_eq_left
  rcases h with h | h
  · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_pos.mpr hab).le)
  · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_pos.mpr hbc).le)

private theorem ear_linear_coordinate_lineMap
    (L : ℂ →L[ℝ] ℝ) (u v : ℂ) (r : ℝ) :
    L (AffineMap.lineMap u v r) = L u + r * (L v - L u) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

/-- One clean triangular ear of the actual polygon chart has a
continuous contraction through embedded arcs, affine on both original
cells for every stage. The final redundant vertex stays at its same
parameter on the contracted segment. -/
theorem exists_simple_polygon_ear_contraction
    (p : ℝ → ℂ) (hp : Continuous p) {a₀ a b c b₀ : ℝ}
    (_ha : a₀ ≤ a) (hab : a < b) (hbc : b < c) (_hc : c ≤ b₀)
    (hInj : InjOn p (Icc a₀ b₀))
    (hLeft : ∀ x ∈ Icc a b,
      p x = AffineMap.lineMap (p a) (p b) ((x - a) / (b - a)))
    (hRight : ∀ x ∈ Icc b c,
      p x = AffineMap.lineMap (p b) (p c) ((x - b) / (c - b)))
    (hNondeg : cornerDet ((b - a)⁻¹ • (p b - p a)) ((c - b)⁻¹ • (p c - p b)) ≠ 0)
    (hClean : ∀ x ∈ Icc a₀ b₀, x ∉ Icc a c →
      p x ∉ convexHull ℝ ({p a, p b, p c} : Set ℂ)) :
    let m := AffineMap.lineMap (p a) (p c) ((b - a) / (c - a))
    let w (s : ℝ) := AffineMap.lineMap (p b) m s
    ∃ F : ℝ × ℝ → ℂ, Continuous F ∧
      (∀ x, F (0, x) = p x) ∧
      (∀ s x, x ∉ Icc a c → F (s, x) = p x) ∧
      (∀ s x, x ∈ Icc a b → F (s, x) = AffineMap.lineMap (p a) (w s) ((x - a) / (b - a))) ∧
      (∀ s x, x ∈ Icc b c → F (s, x) = AffineMap.lineMap (w s) (p c) ((x - b) / (c - b))) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, MapsTo (fun x => F (s, x)) (Icc a c)
        (convexHull ℝ ({p a, p b, p c} : Set ℂ))) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun x => F (s, x)) (Icc a₀ b₀)) ∧
      ∀ x ∈ Icc a c, F (1, x) = AffineMap.lineMap (p a) (p c) ((x - a) / (c - a)) := by
  let m := AffineMap.lineMap (p a) (p c) ((b - a) / (c - a))
  let w (s : ℝ) := AffineMap.lineMap (p b) m s
  let T := convexHull ℝ ({p a, p b, p c} : Set ℂ)
  let F (z : ℝ × ℝ) := p z.2 + earTent a b c z.2 • (w z.1 - p b)
  have ht : Continuous (earTent a b c) :=
    continuous_const.max (((continuous_id.sub continuous_const).div_const _).min
      ((continuous_const.sub continuous_id).div_const _))
  have hw : Continuous w := by
    simp only [w, AffineMap.lineMap_apply_module]
    exact ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hF : Continuous F := (hp.comp continuous_snd).add
    ((ht.comp continuous_snd).smul ((hw.comp continuous_fst).sub continuous_const))
  have hOut (s x : ℝ) (hx : x ∉ Icc a c) : F (s, x) = p x := by
    simp only [F, earTent_off hab hbc hx, zero_smul, add_zero]
  have hL (s x : ℝ) (hx : x ∈ Icc a b) :
      F (s, x) = AffineMap.lineMap (p a) (w s) ((x - a) / (b - a)) := by
    dsimp only [F]
    rw [hLeft x hx, earTent_left hab hbc hx]
    simp only [AffineMap.lineMap_apply_module]
    module
  have hR (s x : ℝ) (hx : x ∈ Icc b c) :
      F (s, x) = AffineMap.lineMap (w s) (p c) ((x - b) / (c - b)) := by
    dsimp only [F]
    rw [hRight x hx, earTent_right hab hbc hx]
    have hRat : (c - x) / (c - b) = 1 - (x - b) / (c - b) := by
      field_simp [sub_ne_zero.mpr hbc.ne']
      ring
    rw [hRat]
    simp only [AffineMap.lineMap_apply_module]
    module
  have hFrac {u v x : ℝ} (huv : u < v) (hx : x ∈ Icc u v) :
      (x - u) / (v - u) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr huv).le,
      (div_le_iff₀ (sub_pos.mpr huv)).mpr (by linarith [hx.2])⟩
  have hConv : Convex ℝ T := convex_convexHull ℝ _
  have hTA : p a ∈ T := subset_convexHull ℝ _ (by simp)
  have hTB : p b ∈ T := subset_convexHull ℝ _ (by simp)
  have hTC : p c ∈ T := subset_convexHull ℝ _ (by simp)
  have hmT : m ∈ T := by
    apply hConv.segment_subset hTA hTC
    rw [segment_eq_image_lineMap]
    exact ⟨_, hFrac (hab.trans hbc) ⟨hab.le, hbc.le⟩, rfl⟩
  have hwT (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : w s ∈ T := by
    apply hConv.segment_subset hTB hmT
    rw [segment_eq_image_lineMap]
    exact ⟨s, hs, rfl⟩
  have hTrack (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      MapsTo (fun x => F (s, x)) (Icc a c) T := by
    intro x hx
    change F (s, x) ∈ T
    by_cases h : x ≤ b
    · rw [hL s x ⟨hx.1, h⟩]
      apply hConv.segment_subset hTA (hwT s hs)
      rw [segment_eq_image_lineMap]
      exact ⟨_, hFrac hab ⟨hx.1, h⟩, rfl⟩
    · rw [hR s x ⟨le_of_not_ge h, hx.2⟩]
      apply hConv.segment_subset (hwT s hs) hTC
      rw [segment_eq_image_lineMap]
      exact ⟨_, hFrac hbc ⟨le_of_not_ge h, hx.2⟩, rfl⟩
  obtain ⟨L, hLu, hLv⟩ := exists_normalized_corner_projection hNondeg
  have hAB : L (p b) - L (p a) = b - a := by
    simp only [map_smul, smul_eq_mul, map_sub] at hLu
    have h : (L (p b) - L (p a)) / (b - a) = 1 := by
      rw [div_eq_mul_inv, mul_comm]
      exact hLu
    simpa only [one_mul] using (div_eq_iff (sub_ne_zero.mpr hab.ne')).mp h
  have hBC : L (p c) - L (p b) = c - b := by
    simp only [map_smul, smul_eq_mul, map_sub] at hLv
    have h : (L (p c) - L (p b)) / (c - b) = 1 := by
      rw [div_eq_mul_inv, mul_comm]
      exact hLv
    simpa only [one_mul] using (div_eq_iff (sub_ne_zero.mpr hbc.ne')).mp h
  have hAC : L (p c) - L (p a) = c - a := by linarith
  have hLm : L m = L (p b) := by
    rw [ear_linear_coordinate_lineMap, hAC, div_mul_cancel₀ _ (sub_ne_zero.mpr (hab.trans hbc).ne')]
    linarith
  have hLw (s : ℝ) : L (w s) = L (p b) := by
    rw [ear_linear_coordinate_lineMap, hLm, sub_self, mul_zero, add_zero]
  have hParameter (s x : ℝ) (hx : x ∈ Icc a c) : L (F (s, x)) = L (p a) + (x - a) := by
    by_cases h : x ≤ b
    · rw [hL s x ⟨hx.1, h⟩, ear_linear_coordinate_lineMap, hLw, hAB,
        div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
    · rw [hR s x ⟨le_of_not_ge h, hx.2⟩, ear_linear_coordinate_lineMap, hLw, hBC,
        div_mul_cancel₀ _ (sub_ne_zero.mpr hbc.ne')]
      linarith
  refine ⟨F, hF, ?_, hOut, hL, hR, hTrack, ?_, ?_⟩
  · intro x
    simp [F, w]
  · intro s hs x hx y hy hxy
    change F (s, x) = F (s, y) at hxy
    by_cases hx' : x ∈ Icc a c
    · by_cases hy' : y ∈ Icc a c
      · have he := congrArg L hxy
        rw [hParameter s x hx', hParameter s y hy'] at he
        linarith
      · have hmem := hTrack s hs hx'
        change F (s, x) ∈ T at hmem
        rw [hxy, hOut s y hy'] at hmem
        exact (hClean y hy hy' hmem).elim
    · by_cases hy' : y ∈ Icc a c
      · have hmem := hTrack s hs hy'
        change F (s, y) ∈ T at hmem
        rw [← hxy, hOut s x hx'] at hmem
        exact (hClean x hx hx' hmem).elim
      exact hInj hx hy ((hOut s x hx').symm.trans (hxy.trans (hOut s y hy')))
  · intro x hx
    have hOne : w 1 = m := AffineMap.lineMap_apply_one _ _
    have d₁ := sub_ne_zero.mpr hab.ne'
    have d₂ := sub_ne_zero.mpr hbc.ne'
    have d₃ := sub_ne_zero.mpr (hab.trans hbc).ne'
    have d₁' : -a + b ≠ 0 := by linarith
    have d₂' : -b + c ≠ 0 := by linarith
    have d₃' : -a + c ≠ 0 := by linarith
    by_cases h : x ≤ b
    · rw [hL 1 x ⟨hx.1, h⟩, hOne]
      dsimp only [m]
      simp only [AffineMap.lineMap_apply_module, smul_add, smul_smul]
      match_scalars
      all_goals field_simp [d₁,d₂,d₃,d₁',d₂',d₃'] <;> ring
    · rw [hR 1 x ⟨le_of_not_ge h, hx.2⟩, hOne]
      dsimp only [m]
      simp only [AffineMap.lineMap_apply_module, smul_add, smul_smul]
      match_scalars
      all_goals field_simp [d₁,d₂,d₃,d₁',d₂',d₃']; ring


end WP.Spectral.RelativeGeodesic

end

section

/-! A clean ear may span multiple original time cells. Its contraction
still gives exact affine formulas on every original fine cell. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Function Set

namespace WP.Spectral.RelativeGeodesic

/-- Restrict an affine arc formula to any shorter ordered parameter
interval. -/
theorem affine_time_formula_on_subinterval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (p q : E) {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hca : a ≤ c) (hdb : d ≤ b)
    (h : ∀ x ∈ Icc a b, f x = AffineMap.lineMap p q ((x-a)/(b-a)))
    (x : ℝ) (hx : x ∈ Icc c d) :
    f x = AffineMap.lineMap (f c) (f d) ((x-c)/(d-c)) := by
  have hC : c ∈ Icc a b := ⟨hca,hcd.le.trans hdb⟩
  have hD : d ∈ Icc a b := ⟨hca.trans hcd.le,hdb⟩
  have hX : x ∈ Icc a b := ⟨hca.trans hx.1,hx.2.trans hdb⟩
  rw [h x hX,h c hC,h d hD]
  simp only [AffineMap.lineMap_apply_module,smul_add,smul_smul]
  match_scalars <;> field_simp [sub_ne_zero.mpr hab.ne',sub_ne_zero.mpr hcd.ne'] <;> ring

private theorem lineMap_move_left_vertex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b c : E) (s u : ℝ) :
    AffineMap.lineMap (AffineMap.lineMap a b s) c u =
      AffineMap.lineMap (AffineMap.lineMap a c u) (AffineMap.lineMap b c u) s := by
  simp only [AffineMap.lineMap_apply_module,smul_add,smul_smul]
  module

private theorem lineMap_move_right_vertex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b c : E) (s u : ℝ) :
    AffineMap.lineMap a (AffineMap.lineMap b c s) u =
      AffineMap.lineMap (AffineMap.lineMap a b u) (AffineMap.lineMap a c u) s := by
  simp only [AffineMap.lineMap_apply_module,smul_add,smul_smul]
  module

/-- The clean ear interpolates its actual fine vertices and leaves every
other original parameter unchanged. There is no need to discard any
break time while making the ear straight. -/
theorem exists_clean_ear_motion_affine_on_original_fine_cells
    (t : ℕ → ℝ) (ht : StrictMono t) (n i j k : ℕ)
    (hij : i < j) (hjk : j < k) (hkn : k ≤ n+1)
    (p : ℝ → ℂ) (hp : Continuous p)
    (hInj : InjOn p (Icc (t 0) (t (n+1))))
    (hFine : ∀ u ≤ n, ∀ x ∈ Icc (t u) (t (u+1)),
      p x = AffineMap.lineMap (p (t u)) (p (t (u+1))) ((x-t u)/(t (u+1)-t u)))
    (hLeft : ∀ x ∈ Icc (t i) (t j),
      p x = AffineMap.lineMap (p (t i)) (p (t j)) ((x-t i)/(t j-t i)))
    (hRight : ∀ x ∈ Icc (t j) (t k),
      p x = AffineMap.lineMap (p (t j)) (p (t k)) ((x-t j)/(t k-t j)))
    (hNondeg : cornerDet ((t j-t i)⁻¹ • (p (t j)-p (t i)))
      ((t k-t j)⁻¹ • (p (t k)-p (t j))) ≠ 0)
    (hClean : ∀ x ∈ Icc (t 0) (t (n+1)), x ∉ Icc (t i) (t k) →
      p x ∉ convexHull ℝ ({p (t i),p (t j),p (t k)} : Set ℂ)) :
    ∃ (F : ℝ × ℝ → ℂ), Continuous F ∧
      (∀ x, F (0,x) = p x) ∧
      (∀ s x, x ∉ Ioo (t i) (t k) → F (s,x) = p x) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun x => F (s,x)) (Icc (t 0) (t (n+1)))) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, MapsTo (fun x => F (s,x)) (Icc (t i) (t k))
        (convexHull ℝ ({p (t i),p (t j),p (t k)} : Set ℂ))) ∧
      (∀ x ∈ Icc (t i) (t k),
        F (1,x) = AffineMap.lineMap (p (t i)) (p (t k)) ((x-t i)/(t k-t i))) ∧
      (∀ s x, F (s,x) = AffineMap.lineMap (p x) (F (1,x)) s) ∧
      ∀ u ≤ n, ∀ s x, x ∈ Icc (t u) (t (u+1)) →
        F (s,x) = AffineMap.lineMap (F (s,t u)) (F (s,t (u+1))) ((x-t u)/(t (u+1)-t u)) := by
  let a := t i
  let b := t j
  let c := t k
  let M := AffineMap.lineMap (p a) (p c) ((b-a)/(c-a))
  let W (s : ℝ) := AffineMap.lineMap (p b) M s
  obtain ⟨F,hF,h₀,hRaw,hL,hR,hTG,hIn,hFin⟩ := exists_simple_polygon_ear_contraction p hp
    (ht.monotone (Nat.zero_le i)) (ht hij) (ht hjk) (ht.monotone hkn) hInj hLeft hRight hNondeg hClean
  have hOut (s x : ℝ) (hx : x ∉ Ioo a c) : F (s,x) = p x := by
    by_cases hx' : x ∈ Icc a c
    · have h : x = a ∨ x = c := by
        by_contra! he
        exact hx ⟨lt_of_le_of_ne hx'.1 he.1.symm,lt_of_le_of_ne hx'.2 he.2⟩
      rcases h with rfl | rfl
      · rw [hL s a ⟨le_rfl,(ht hij).le⟩,sub_self,zero_div,AffineMap.lineMap_apply_zero]
      · rw [hR s c ⟨(ht hjk).le,le_rfl⟩,div_self (sub_ne_zero.mpr (ht hjk).ne'),AffineMap.lineMap_apply_one]
    · exact hRaw s x hx'
  have hW : W 1 = M := AffineMap.lineMap_apply_one _ _
  have hInterp (s x : ℝ) : F (s,x) = AffineMap.lineMap (p x) (F (1,x)) s := by
    by_cases hx : x ∈ Icc a c
    · by_cases h : x ≤ b
      · have hx' : x ∈ Icc a b := ⟨hx.1,h⟩
        rw [hL s x hx', hL 1 x hx',hLeft x hx']
        change AffineMap.lineMap (p a) (W s) ((x-a)/(b-a)) =
          AffineMap.lineMap (AffineMap.lineMap (p a) (p b) ((x-a)/(b-a)))
            (AffineMap.lineMap (p a) (W 1) ((x-a)/(b-a))) s
        rw [hW, lineMap_move_right_vertex]
      · have hx' : x ∈ Icc b c := ⟨le_of_not_ge h,hx.2⟩
        rw [hR s x hx',hR 1 x hx',hRight x hx']
        change AffineMap.lineMap (W s) (p c) ((x-b)/(c-b)) =
          AffineMap.lineMap (AffineMap.lineMap (p b) (p c) ((x-b)/(c-b)))
            (AffineMap.lineMap (W 1) (p c) ((x-b)/(c-b))) s
        rw [hW,lineMap_move_left_vertex]
    · rw [hRaw s x hx,hRaw 1 x hx,AffineMap.lineMap_same]
      rfl
  refine ⟨F,hF,h₀,hOut,hIn,hTG,hFin,hInterp,?_⟩
  intro u hu s x hx
  by_cases hA : u < i
  · have hoff (y : ℝ) (hy : y ∈ Icc (t u) (t (u+1))) : F (s,y) = p y :=
      hOut s y (fun h => h.1.not_ge (hy.2.trans (ht.monotone hA)))
    have ho := (ht (Nat.lt_succ_self u)).le
    rw [hoff x hx,hoff _ ⟨le_rfl,ho⟩,hoff _ ⟨ho,le_rfl⟩]
    exact hFine u hu x hx
  by_cases hB : u < j
  · exact affine_time_formula_on_subinterval (fun y => F (s,y)) (p a) (W s)
      (ht hij) (ht (Nat.lt_succ_self u)) (ht.monotone (le_of_not_gt hA)) (ht.monotone hB) (hL s) x hx
  by_cases hC : u < k
  · exact affine_time_formula_on_subinterval (fun y => F (s,y)) (W s) (p c)
      (ht hjk) (ht (Nat.lt_succ_self u)) (ht.monotone (le_of_not_gt hB)) (ht.monotone hC) (hR s) x hx
  have hoff (y : ℝ) (hy : y ∈ Icc (t u) (t (u+1))) : F (s,y) = p y :=
    hOut s y (fun h => h.2.not_ge ((ht.monotone (le_of_not_gt hC)).trans hy.1))
  have ho := (ht (Nat.lt_succ_self u)).le
  rw [hoff x hx,hoff _ ⟨le_rfl,ho⟩,hoff _ ⟨ho,le_rfl⟩]
  exact hFine u hu x hx


end WP.Spectral.RelativeGeodesic

end

section

/-! Deleting an interior polygon vertex preserves the exact affine time
formulas on all surviving intervals. -/

noncomputable section
set_option autoImplicit false

open Set

namespace WP.Spectral.RelativeGeodesic

/-- Embed the surviving ordered indices after one deletion. -/
def omitPolygonKnot (k i : ℕ) : ℕ := if i < k then i else i+1

theorem strictMono_omitPolygonKnot (k : ℕ) : StrictMono (omitPolygonKnot k) := by
  intro i j hij
  unfold omitPolygonKnot
  split <;> split <;> omega

/-- After an ear is contracted, its chord is the formula for the one
new interval, and the untouched intervals keep their literal times. -/
theorem affine_arc_after_deleting_interior_knot
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℕ → ℝ) (hτ : StrictMono τ) (n k : ℕ) (hk₀ : 0 < k) (_hk₁ : k ≤ n)
    (p q : ℝ → E)
    (hP : ∀ i ≤ n, ∀ x ∈ Icc (τ i) (τ (i+1)),
      p x = AffineMap.lineMap (p (τ i)) (p (τ (i+1))) ((x-τ i)/(τ (i+1)-τ i)))
    (hFixed : EqOn q p (Ioo (τ (k-1)) (τ (k+1)))ᶜ)
    (hChord : ∀ x ∈ Icc (τ (k-1)) (τ (k+1)),
      q x = AffineMap.lineMap (p (τ (k-1))) (p (τ (k+1)))
        ((x-τ (k-1))/(τ (k+1)-τ (k-1)))) :
    let σ := τ ∘ omitPolygonKnot k
    StrictMono σ ∧
      (∀ i ≤ n, q (σ i) = p (σ i)) ∧
      ∀ i < n, ∀ x ∈ Icc (σ i) (σ (i+1)),
        q x = AffineMap.lineMap (q (σ i)) (q (σ (i+1))) ((x-σ i)/(σ (i+1)-σ i)) := by
  let σ := τ ∘ omitPolygonKnot k
  have hBefore (i : ℕ) (hi : i < k) : σ i = τ i := by simp [σ,omitPolygonKnot,hi]
  have hAfter (i : ℕ) (hi : k ≤ i) : σ i = τ (i+1) := by simp [σ,omitPolygonKnot,hi.not_gt]
  have hAt (i : ℕ) : q (σ i) = p (σ i) := by
    apply hFixed
    intro h
    by_cases hi : i < k
    · rw [hBefore i hi] at h
      exact h.1.not_ge (hτ.monotone (by omega))
    · rw [hAfter i (le_of_not_gt hi)] at h
      exact h.2.not_ge (hτ.monotone (by omega))
  refine ⟨hτ.comp (strictMono_omitPolygonKnot k),fun i _ => hAt i,?_⟩
  intro i hi x hx
  change x ∈ Icc (σ i) (σ (i+1)) at hx
  change q x = AffineMap.lineMap (q (σ i)) (q (σ (i+1))) ((x-σ i)/(σ (i+1)-σ i))
  rw [hAt i,hAt (i+1)]
  by_cases h₀ : i+1 < k
  · rw [hBefore i (by omega),hBefore (i+1) h₀] at hx ⊢
    have he : q x = p x := hFixed
      (fun h => h.1.not_ge (hx.2.trans (hτ.monotone (by omega))))
    exact he.trans (hP i (by omega) x hx)
  by_cases h₁ : i+1 = k
  · have hI : i = k-1 := by omega
    rw [hBefore i (by omega),hAfter (i+1) (by omega),hI] at hx ⊢
    have he : k-1+1+1 = k+1 := by omega
    simpa only [he] using hChord x (by simpa only [he] using hx)
  rw [hAfter i (by omega),hAfter (i+1) (by omega)] at hx ⊢
  have he : q x = p x := hFixed
    (fun h => h.2.not_ge ((hτ.monotone (by omega)).trans hx.1))
  exact he.trans (hP (i+1) (by omega) x hx)


end WP.Spectral.RelativeGeodesic

end
