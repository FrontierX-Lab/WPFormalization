import Papers.WP.Proof.Analysis.Painleve.CCH.Note9RootSeparation
import Mathlib.Analysis.Convex.PathConnected

/-! The explicit bounded open region under the actual Note9 graph, not an assumed inside. -/
noncomputable section
namespace WP.Analysis.PainleveOriginalContour
open Complex Set Filter Metric PainleveNativeElliptic PainleveCardano PainleveNativeNote9Graph
open PainleveNote9FullDomain PainleveNativeExpandedLower PainleveNativeLowerContour
open PainleveNativeContourVariation
open scoped Topology

def note9GraphLattice (x : ℝ) : ℝ :=
  min (max 0 (min ((x + 4) / 3) (1 / 3)))
    (max (-x - 2) (min x (max ((6 - x) / 17) 0)))

lemma note9GraphLattice_piece (i : Fin 6) {x : ℝ}
    (hx : x ∈ Icc (note9X i.castSucc) (note9X i.succ)) :
    note9GraphLattice x = note9F i x := by
  fin_cases i <;> norm_num [note9X, note9F] at hx ⊢ <;> dsimp only [note9GraphLattice]
  · rw [min_eq_left (show (x + 4) / 3 ≤ (1 / 3 : ℝ) by linarith)]
    rw [max_eq_left (show (x + 4) / 3 ≤ 0 by linarith)]
    rw [max_eq_left (show 0 ≤ (6 - x) / 17 by linarith)]
    rw [min_eq_left (show x ≤ (6 - x) / 17 by linarith)]
    rw [max_eq_left (show x ≤ -x - 2 by linarith)]
    rw [min_eq_left (show 0 ≤ -x - 2 by linarith)]
  · rw [min_eq_left (show (x + 4) / 3 ≤ (1 / 3 : ℝ) by linarith)]
    rw [max_eq_right (show 0 ≤ (x + 4) / 3 by linarith)]
    rw [max_eq_left (show 0 ≤ (6 - x) / 17 by linarith)]
    rw [min_eq_left (show x ≤ (6 - x) / 17 by linarith)]
    rw [max_eq_left (show x ≤ -x - 2 by linarith)]
    rw [min_eq_left (show (x + 4) / 3 ≤ -x - 2 by linarith)]
  · rw [min_eq_right (show (1 / 3 : ℝ) ≤ (x + 4) / 3 by linarith)]
    rw [max_eq_right (show 0 ≤ (1 / 3 : ℝ) by linarith)]
    rw [max_eq_left (show 0 ≤ (6 - x) / 17 by linarith)]
    rw [min_eq_left (show x ≤ (6 - x) / 17 by linarith)]
    rw [max_eq_left (show x ≤ -x - 2 by linarith)]
    rw [min_eq_left (show (1 / 3 : ℝ) ≤ -x - 2 by linarith)]
  · rw [min_eq_right (show (1 / 3 : ℝ) ≤ (x + 4) / 3 by linarith)]
    rw [max_eq_right (show 0 ≤ (1 / 3 : ℝ) by linarith)]
    rw [max_eq_left (show 0 ≤ (6 - x) / 17 by linarith)]
    rw [min_eq_left (show x ≤ (6 - x) / 17 by linarith)]
    rw [max_eq_left (show x ≤ -x - 2 by linarith)]
    rw [min_eq_right (show -x - 2 ≤ (1 / 3 : ℝ) by linarith)]
  · rw [min_eq_right (show (1 / 3 : ℝ) ≤ (x + 4) / 3 by linarith)]
    rw [max_eq_right (show 0 ≤ (1 / 3 : ℝ) by linarith)]
    rw [max_eq_left (show 0 ≤ (6 - x) / 17 by linarith)]
    rw [min_eq_left (show x ≤ (6 - x) / 17 by linarith)]
    rw [max_eq_right (show -x - 2 ≤ x by linarith)]
    rw [min_eq_right (show x ≤ (1 / 3 : ℝ) by linarith)]
  · rw [min_eq_right (show (1 / 3 : ℝ) ≤ (x + 4) / 3 by linarith)]
    rw [max_eq_right (show 0 ≤ (1 / 3 : ℝ) by linarith)]
    rw [max_eq_left (show 0 ≤ (6 - x) / 17 by linarith)]
    rw [min_eq_right (show (6 - x) / 17 ≤ x by linarith)]
    rw [max_eq_right (show -x - 2 ≤ (6 - x) / 17 by linarith)]
    rw [min_eq_right (show (6 - x) / 17 ≤ (1 / 3 : ℝ) by linarith)]

lemma note9GraphHeight_eq_lattice (x : ℝ) : note9GraphHeight x = note9GraphLattice x := by
  by_cases hl : x ≤ -6
  · have hz : note9GraphHeight x = 0 := by
      dsimp only [note9GraphHeight]
      repeat' first | rw [max_eq_left (by linarith)] | rw [max_eq_right (by linarith)]
      ring
    rw [hz]
    dsimp only [note9GraphLattice]
    rw [min_eq_left (show (x + 4) / 3 ≤ (1 / 3 : ℝ) by linarith)]
    rw [max_eq_left (show (x + 4) / 3 ≤ 0 by linarith)]
    rw [max_eq_left (show 0 ≤ (6 - x) / 17 by linarith)]
    rw [min_eq_left (show x ≤ (6 - x) / 17 by linarith)]
    rw [max_eq_left (show x ≤ -x - 2 by linarith)]
    rw [min_eq_left (show 0 ≤ -x - 2 by linarith)]
  by_cases hr : 6 ≤ x
  · have hz : note9GraphHeight x = 0 := by
      dsimp only [note9GraphHeight]
      repeat' rw [max_eq_left (by linarith)]
      ring
    rw [hz]
    dsimp only [note9GraphLattice]
    rw [min_eq_right (show (1 / 3 : ℝ) ≤ (x + 4) / 3 by linarith)]
    rw [max_eq_right (show 0 ≤ (1 / 3 : ℝ) by linarith)]
    rw [max_eq_right (show (6 - x) / 17 ≤ 0 by linarith)]
    rw [min_eq_right (show (0 : ℝ) ≤ x by linarith)]
    rw [max_eq_right (show -x - 2 ≤ 0 by linarith)]
    rw [min_eq_right (show (0 : ℝ) ≤ (1 / 3 : ℝ) by linarith)]
  obtain ⟨i, hi⟩ := note9GraphHeight_index (show x ∈ Icc (-6 : ℝ) 6 by
    constructor <;> linarith)
  rw [note9GraphHeight_piece i hi, note9GraphLattice_piece i hi]

lemma radial_affine (a b x t : ℝ) (hb : -2 ≤ b) (ht : t ∈ Icc (0 : ℝ) 1) :
    t * (a * x + b) - 2 * (1 - t) ≤ a * (t * x) + b := by
  nlinarith [mul_nonneg (by linarith [ht.2] : 0 ≤ 1 - t) (by linarith : 0 ≤ b + 2)]

lemma radial_min {a b c d t : ℝ} (ht : 0 ≤ t)
    (ha : t * a - 2 * (1 - t) ≤ c) (hb : t * b - 2 * (1 - t) ≤ d) :
    t * min a b - 2 * (1 - t) ≤ min c d := by
  exact le_min (le_trans (by nlinarith [mul_le_mul_of_nonneg_left (min_le_left a b) ht]) ha)
    (le_trans (by nlinarith [mul_le_mul_of_nonneg_left (min_le_right a b) ht]) hb)

lemma radial_max {a b c d t : ℝ} (ha : t * a - 2 * (1 - t) ≤ c)
    (hb : t * b - 2 * (1 - t) ≤ d) :
    t * max a b - 2 * (1 - t) ≤ max c d := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    exact hb.trans (le_max_right _ _)
  · rw [max_eq_left h]
    exact ha.trans (le_max_left _ _)

lemma note9GraphHeight_radial (x : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t * note9GraphHeight x - 2 * (1 - t) ≤ note9GraphHeight (t * x) := by
  rw [note9GraphHeight_eq_lattice, note9GraphHeight_eq_lattice]
  dsimp only [note9GraphLattice]
  have h0 := radial_affine 0 0 x t (by norm_num) ht
  have h1 := radial_affine (1 / 3) (4 / 3) x t (by norm_num) ht
  have h2 := radial_affine 0 (1 / 3) x t (by norm_num) ht
  have h3 := radial_affine (-1) (-2) x t (by norm_num) ht
  have h4 := radial_affine 1 0 x t (by norm_num) ht
  have h5 := radial_affine (-1 / 17) (6 / 17) x t (by norm_num) ht
  convert radial_min ht.1 (radial_max h0 (radial_min ht.1 h1 h2))
    (radial_max h3 (radial_min ht.1 h4 (radial_max h5 h0))) using 1 <;> ring

def note9EnclosedRegion : Set ℂ := {u | ‖u‖ < 6 ∧ u.im < note9GraphHeight u.re}
def note9ClosedRegion : Set ℂ := {u | ‖u‖ ≤ 6 ∧ u.im ≤ note9GraphHeight u.re}
def note9InteriorAnchor : ℂ := -3 * I

lemma note9EnclosedRegion_open : IsOpen note9EnclosedRegion :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt Complex.continuous_im (note9GraphHeight_continuous.comp Complex.continuous_re))

lemma note9ClosedRegion_closed : IsClosed note9ClosedRegion :=
  (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le Complex.continuous_im
      (note9GraphHeight_continuous.comp Complex.continuous_re))

lemma note9EnclosedRegion_bounded : Bornology.IsBounded note9EnclosedRegion := by
  exact (isBounded_ball (x := (0 : ℂ)) (r := (6 : ℝ))).subset (by
    intro u hu
    simpa only [mem_ball, dist_zero_right] using hu.1)

lemma note9Anchor_mem : note9InteriorAnchor ∈ note9EnclosedRegion := by
  norm_num [note9InteriorAnchor, note9EnclosedRegion, note9GraphHeight, norm_mul]

lemma note9_contract_mem {u : ℂ} (hu : u ∈ note9ClosedRegion) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) :
    (1 - t : ℝ) • note9InteriorAnchor + t • u ∈ note9EnclosedRegion := by
  have h1t : 0 ≤ 1 - t := by linarith [ht.2]
  have hn : ‖(1 - t : ℝ) • note9InteriorAnchor + t • u‖ < 6 := by
    calc
      _ ≤ ‖(1 - t : ℝ) • note9InteriorAnchor‖ + ‖t • u‖ := norm_add_le _ _
      _ = (1 - t) * 3 + t * ‖u‖ := by
        have hc : ‖note9InteriorAnchor‖ = 3 := by norm_num [note9InteriorAnchor, norm_mul]
        simp only [norm_smul, hc, Real.norm_eq_abs, abs_of_nonneg h1t, abs_of_nonneg ht.1]
      _ ≤ (1 - t) * 3 + t * 6 := by
        nlinarith [mul_le_mul_of_nonneg_left hu.1 ht.1]
      _ < 6 := by linarith [ht.2]
  refine ⟨hn, ?_⟩
  have hr := note9GraphHeight_radial u.re (show t ∈ Icc (0 : ℝ) 1 from ⟨ht.1, ht.2.le⟩)
  have hi := mul_le_mul_of_nonneg_left hu.2 ht.1
  norm_num [note9InteriorAnchor, Complex.real_smul] at *
  nlinarith

lemma note9EnclosedRegion_closure : closure note9EnclosedRegion = note9ClosedRegion := by
  apply le_antisymm
  · exact closure_minimal (fun _ hu ↦ ⟨hu.1.le, hu.2.le⟩) note9ClosedRegion_closed
  intro u hu
  have hc : Continuous (fun t : ℝ ↦ (1 - t) • note9InteriorAnchor + t • u) := by fun_prop
  have hh : Tendsto (fun t : ℝ ↦ (1 - t) • note9InteriorAnchor + t • u)
      (𝓝[<] (1 : ℝ)) (𝓝 u) := by
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  exact mem_closure_of_tendsto hh (he.mono fun t ht ↦ note9_contract_mem hu ⟨ht.1.le, ht.2⟩)

lemma note9EnclosedRegion_starConvex : StarConvex ℝ note9InteriorAnchor note9EnclosedRegion := by
  intro u hu a b ha hb hab
  have hble : b ≤ 1 := by linarith
  rcases eq_or_lt_of_le hble with h | h
  · subst b
    have : a = 0 := by linarith
    simpa [this] using hu
  · have he : a = 1 - b := by linarith
    rw [he]
    exact note9_contract_mem ⟨hu.1.le, hu.2.le⟩ ⟨hb, h⟩

lemma note9EnclosedRegion_pathConnected : IsPathConnected note9EnclosedRegion :=
  note9EnclosedRegion_starConvex.isPathConnected note9Anchor_mem

lemma note9EnclosedRegion_frontier : frontier note9EnclosedRegion =
    {u : ℂ | ‖u‖ ≤ 6 ∧ u.im ≤ note9GraphHeight u.re ∧
      (‖u‖ = 6 ∨ u.im = note9GraphHeight u.re)} := by
  rw [frontier, note9EnclosedRegion_closure, note9EnclosedRegion_open.interior_eq]
  ext u
  simp only [Set.mem_sdiff, note9ClosedRegion, note9EnclosedRegion, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hn, hy⟩, hnot⟩
    refine ⟨hn, hy, ?_⟩
    by_cases he : ‖u‖ = 6
    · exact Or.inl he
    · right
      by_contra! h
      exact hnot ⟨lt_of_le_of_ne hn he, lt_of_le_of_ne hy h⟩
  · rintro ⟨hn, hy, he⟩
    refine ⟨⟨hn, hy⟩, ?_⟩
    rintro ⟨hns, hys⟩
    rcases he with he | he <;> linarith

lemma nativeRoot1_mem_enclosed {s : ℂ} (hs : s ∈ note9FullDomain) :
    nativeRoot1 s ∈ note9EnclosedRegion := by
  refine ⟨?_, nativeRoot1_below_graph hs⟩
  have hn : ‖nativeRoot1 s‖ < 4 :=
    nativeCubic_root_norm_lt_four hs.2 (cardanoRoot_equation 2 hs.1)
  linarith

lemma nativeRoot3_mem_enclosed {s : ℂ} (hs : s ∈ note9FullDomain) :
    nativeRoot3 s ∈ note9EnclosedRegion := by
  refine ⟨?_, nativeRoot3_below_graph hs⟩
  have hn : ‖nativeRoot3 s‖ < 4 :=
    nativeCubic_root_norm_lt_four hs.2 (cardanoRoot_equation 0 hs.1)
  linarith

lemma nativeRoot2_not_mem_closure {s : ℂ} (hs : s ∈ note9FullDomain) :
    nativeRoot2 s ∉ closure note9EnclosedRegion := by
  rw [note9EnclosedRegion_closure]
  intro hu
  exact (not_le.mpr (nativeRoot2_above_graph hs)) hu.2

lemma note9GraphHeight_bounds (x : ℝ) : -1 ≤ note9GraphHeight x ∧
    note9GraphHeight x ≤ 1 / 3 := by
  rw [note9GraphHeight_eq_lattice]
  dsimp only [note9GraphLattice]
  have hA : 0 ≤ max 0 (min ((x + 4) / 3) (1 / 3)) := le_max_left _ _
  have hB : -1 ≤ max (-x - 2) (min x (max ((6 - x) / 17) 0)) := by
    by_cases hx : x ≤ -1
    · exact le_trans (by linarith) (le_max_left _ _)
    · apply le_trans _ (le_max_right _ _)
      exact le_min (by linarith) (le_trans (by norm_num) (le_max_right _ _))
  exact ⟨le_min (by linarith) hB, (min_le_left _ _).trans
    (max_le (by norm_num) (min_le_right _ _))⟩

lemma graphPoint_norm_sq (x : ℝ) :
    ‖(x : ℂ) + I * (note9GraphHeight x : ℂ)‖ ^ 2 = x ^ 2 + note9GraphHeight x ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im]
  ring

lemma graphPoint_norm_lt {x : ℝ} (hx : x ∈ Ioo (-6 : ℝ) 6) :
    ‖(x : ℂ) + I * (note9GraphHeight x : ℂ)‖ < 6 := by
  have hxl := hx.1
  have hxr := hx.2
  have hnorm := graphPoint_norm_sq x
  have hb := note9GraphHeight_bounds x
  have hf2 : note9GraphHeight x ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2]
  by_cases hl : x ≤ -4
  · have he : note9GraphHeight x = 0 := by
      rw [note9GraphHeight_piece (0 : Fin 6) (by norm_num [note9X]; exact ⟨hx.1.le, hl⟩)]
      norm_num [note9F]
    rw [he] at hnorm ⊢
    nlinarith [norm_nonneg ((x : ℂ) + I * (0 : ℂ))]
  by_cases hr : 4 ≤ x
  · have he : note9GraphHeight x = (6 - x) / 17 := by
      rw [note9GraphHeight_piece (5 : Fin 6) (by norm_num [note9X]; exact ⟨by linarith, hx.2.le⟩)]
      norm_num [note9F]
    rw [he] at hnorm ⊢
    have hm : 0 < x * (6 - x) := mul_pos (by linarith) (by linarith)
    nlinarith [sq_nonneg (6 - x)]
  have hxsq : x ^ 2 ≤ 16 := by nlinarith
  nlinarith [norm_nonneg ((x : ℂ) + I * (note9GraphHeight x : ℂ))]

lemma graphPoint_norm_le {x : ℝ} (hx : x ∈ Icc (-6 : ℝ) 6) :
    ‖(x : ℂ) + I * (note9GraphHeight x : ℂ)‖ ≤ 6 := by
  rcases eq_or_lt_of_le hx.1 with h | h
  · subst x
    norm_num [note9GraphHeight]
  rcases eq_or_lt_of_le hx.2 with he | he
  · subst x
    norm_num [note9GraphHeight]
  exact (graphPoint_norm_lt ⟨h, he⟩).le

lemma lowerCircle_below_graph {u : ℂ} (hn : ‖u‖ = 6) (hy : u.im ≤ 0) :
    u.im ≤ note9GraphHeight u.re := by
  by_cases h : u.im ≤ -1
  · exact h.trans (note9GraphHeight_bounds u.re).1
  have hs : u.re ^ 2 + u.im ^ 2 = 36 := by
    have hh := Complex.normSq_eq_norm_sq u
    rw [Complex.normSq_apply, hn] at hh
    nlinarith
  have hc : u.re ≤ -2 ∨ 0 ≤ u.re := by
    by_contra! hh
    nlinarith [sq_nonneg (u.re + 1)]
  rcases hc with hl | hr
  · exact hy.trans (note9GraphHeight_nonneg_left hl)
  · exact hy.trans (note9GraphHeight_nonneg_right hr)

lemma upperCircle_above_graph {u : ℂ} (hn : ‖u‖ = 6) (hy : 0 < u.im) :
    note9GraphHeight u.re < u.im := by
  have hx : u.re ∈ Ioo (-6 : ℝ) 6 := by
    have hh := Complex.normSq_eq_norm_sq u
    rw [Complex.normSq_apply, hn] at hh
    have hab := abs_le.mp (Complex.abs_re_le_norm u)
    constructor <;> nlinarith [hab.1, hab.2]
  have hg := graphPoint_norm_lt hx
  have hnorm := graphPoint_norm_sq u.re
  have hsq : u.re ^ 2 + u.im ^ 2 = 36 := by
    have hh := Complex.normSq_eq_norm_sq u
    rw [Complex.normSq_apply, hn] at hh
    nlinarith
  nlinarith [note9GraphHeight_bounds u.re |>.2, norm_nonneg
    ((u.re : ℂ) + I * (note9GraphHeight u.re : ℂ))]

lemma note9_graph_point (i : Fin 6) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    note9Point i 1 p = (note9Real i p : ℂ) + I * (note9GraphHeight (note9Real i p) : ℂ) := by
  rw [note9GraphHeight_piece i (note9Real_mem i hp), ← note9Height_eq]
  simp [note9Point, contourWeight_one]

lemma note9_graph_surjective {x : ℝ} (hx : x ∈ Icc (-6 : ℝ) 6) :
    ∃ (i : Fin 6) (p : ℝ), p ∈ Icc (0 : ℝ) 1 ∧
      note9Point i 1 p = (x : ℂ) + I * (note9GraphHeight x : ℂ) := by
  obtain ⟨i, hi⟩ := note9GraphHeight_index hx
  let d := note9X i.succ - note9X i.castSucc
  have hd : 0 < d := sub_pos.mpr (note9X_increasing i)
  let p := (x - note9X i.castSucc) / d
  have hp : p ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hi.1) hd.le
    · exact (div_le_one hd).mpr (by dsimp only [d]; linarith [hi.2])
  have he : note9Real i p = x := by
    change note9X i.castSucc + d * ((x - note9X i.castSucc) / d) = x
    field_simp [hd.ne']
    ring
  refine ⟨i, p, hp, ?_⟩
  rw [note9_graph_point i hp, he]

lemma terminal_arc_im_nonpos {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    (expandedArc 1 p).im ≤ 0 := by
  have hh : 0 ≤ Real.sin (Real.pi * p) := Real.sin_nonneg_of_mem_Icc
    ⟨mul_nonneg Real.pi_pos.le hp.1, by nlinarith [Real.pi_pos, hp.2]⟩
  rw [terminal_arc_formula]
  norm_num [lowerArcPhase, Complex.exp_im, Complex.mul_re, Complex.mul_im, Real.sin_neg]
  nlinarith

lemma terminal_arc_surjective {u : ℂ} (hn : ‖u‖ = 6) (hy : u.im ≤ 0) :
    ∃ p : ℝ, p ∈ Icc (0 : ℝ) 1 ∧ expandedArc 1 p = u := by
  by_cases hz : u.im = 0
  · have hr : u.re = 6 ∨ u.re = -6 := by
      have hh := Complex.normSq_eq_norm_sq u
      rw [Complex.normSq_apply, hn, hz] at hh
      have he : (u.re - 6) * (u.re + 6) = 0 := by nlinarith
      rcases mul_eq_zero.mp he with he | he
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hr with hr | hr
    · refine ⟨0, by norm_num, ?_⟩
      rw [terminal_arc_formula]
      norm_num [lowerArcPhase_zero]
      exact Complex.ext hr.symm (by simpa using hz.symm)
    · refine ⟨1, by norm_num, ?_⟩
      rw [terminal_arc_formula]
      norm_num [lowerArcPhase_one]
      exact Complex.ext hr.symm (by simpa using hz.symm)
  have hi : u.im < 0 := lt_of_le_of_ne hy hz
  have ha := Complex.arg_neg_iff.mpr hi
  have hl := Complex.neg_pi_lt_arg u
  let p : ℝ := -arg u / Real.pi
  have hp : p ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (by linarith) Real.pi_pos.le
    · apply (div_le_one Real.pi_pos).mpr
      linarith
  refine ⟨p, hp, ?_⟩
  rw [terminal_arc_formula, ← Complex.norm_mul_exp_arg_mul_I u, hn]
  congr 1
  dsimp only [lowerArcPhase, p]
  congr 1
  push_cast
  field_simp

/-- Exact equality with the original seven-piece geometric trace; no inside hypothesis. -/
lemma note9EnclosedRegion_frontier_literal : frontier note9EnclosedRegion =
    {u : ℂ | (∃ (i : Fin 6) (p : ℝ), p ∈ Icc (0 : ℝ) 1 ∧ u = note9Point i 1 p) ∨
      ∃ p : ℝ, p ∈ Icc (0 : ℝ) 1 ∧ u = expandedArc 1 p} := by
  rw [note9EnclosedRegion_frontier]
  ext u
  constructor
  · rintro ⟨hn, hy, hc | hg⟩
    · have him : u.im ≤ 0 := by
        by_contra! hh
        linarith [upperCircle_above_graph hc hh]
      obtain ⟨p, hp, he⟩ := terminal_arc_surjective hc him
      exact Or.inr ⟨p, hp, he.symm⟩
    · have hx : u.re ∈ Icc (-6 : ℝ) 6 := by
        have ha := abs_le.mp (Complex.abs_re_le_norm u)
        constructor <;> linarith [ha.1, ha.2]
      obtain ⟨i, p, hp, he⟩ := note9_graph_surjective hx
      exact Or.inl ⟨i, p, hp, by rw [he]; exact Complex.ext (by simp) (by simpa using hg)⟩
  · rintro (⟨i, p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · have he := note9_graph_point i hp
      have hx : note9Real i p ∈ Icc (-6 : ℝ) 6 := by
        have hr := note9Real_mem i hp
        have hb : -6 ≤ note9X i.castSucc ∧ note9X i.succ ≤ 6 := by
          fin_cases i <;> norm_num [note9X]
        constructor <;> linarith [hr.1, hr.2, hb.1, hb.2]
      rw [he]
      have hy : ((note9Real i p : ℂ) + I * (note9GraphHeight (note9Real i p) : ℂ)).im =
          note9GraphHeight (((note9Real i p : ℂ) +
            I * (note9GraphHeight (note9Real i p) : ℂ)).re) := by simp
      exact ⟨graphPoint_norm_le hx, hy.le, Or.inr hy⟩
    · have hn := terminal_arc_norm p
      exact ⟨hn.le, lowerCircle_below_graph hn (terminal_arc_im_nonpos hp), Or.inl hn⟩

end WP.Analysis.PainleveOriginalContour
