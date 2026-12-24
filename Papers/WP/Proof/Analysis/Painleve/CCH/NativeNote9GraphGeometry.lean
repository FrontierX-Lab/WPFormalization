import Papers.WP.Proof.Analysis.Painleve.CCH.ActualCompactPieceVariationFTC

/-! The literal reversegraph vertices of Note9 and their actual root-free deformation. -/
noncomputable section
namespace WP.Analysis.PainleveNativeNote9Graph
open Complex Set Filter PainleveNativeElliptic PainleveNativeLowerContour
open PainleveNativeContourVariation PainleveNativeExpandedLower
open scoped Topology

def note9X : Fin 7 → ℝ := ![-6, -4, -3, -7 / 3, -1, 1 / 3, 6]
def note9Y : Fin 7 → ℝ := ![0, 0, 1 / 3, 1 / 3, -1, 1 / 3, 0]
def note9F : Fin 6 → ℝ → ℝ :=
  ![fun _ => 0, fun x => (x + 4) / 3, fun _ => 1 / 3,
    fun x => -x - 2, fun x => x, fun x => (6 - x) / 17]

def note9Real (i : Fin 6) (p : ℝ) : ℝ :=
  note9X i.castSucc + (note9X i.succ - note9X i.castSucc) * p
def note9Height (i : Fin 6) (p : ℝ) : ℝ :=
  note9Y i.castSucc + (note9Y i.succ - note9Y i.castSucc) * p
def note9Point (i : Fin 6) (l p : ℝ) : ℂ :=
  (note9Real i p : ℂ) + I * (contourWeight l : ℂ) * (note9Height i p : ℂ)
def note9Vertex (l : ℝ) (i : Fin 7) : ℂ :=
  (note9X i : ℂ) + I * (contourWeight l : ℂ) * (note9Y i : ℂ)

lemma note9X_increasing (i : Fin 6) : note9X i.castSucc < note9X i.succ := by
  fin_cases i <;> norm_num [note9X]

lemma note9Real_mem (i : Fin 6) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    note9Real i p ∈ Icc (note9X i.castSucc) (note9X i.succ) := by
  have h := (note9X_increasing i).le
  have h1 := mul_nonneg (sub_nonneg.mpr h) hp.1
  have h2 := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hp.2)
  dsimp [note9Real]
  constructor <;> nlinarith

lemma note9Height_eq (i : Fin 6) (p : ℝ) : note9Height i p = note9F i (note9Real i p) := by
  fin_cases i <;> norm_num [note9Height, note9Real, note9X, note9Y, note9F] <;> ring

lemma cubic_height_im (x y k : ℝ) :
    (nativeCubic ((x : ℂ) + I * (k : ℂ) * (y : ℂ)) 0).im =
      k * y * (x * (x + 2) - k ^ 2 * y ^ 2 / 3) := by
  simp [nativeCubic, pow_succ, Complex.mul_re, Complex.mul_im]
  ring

lemma cubic_height_nonneg_of_base {x y k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1)
    (hy : 0 ≤ y) (hb : 0 ≤ x * (x + 2) - y ^ 2 / 3) :
    0 ≤ k * y * (x * (x + 2) - k ^ 2 * y ^ 2 / 3) := by
  have hksq : k ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hk.1 (sub_nonneg.mpr hk.2)]
  have hm := mul_le_mul_of_nonneg_right hksq (sq_nonneg y)
  exact mul_nonneg (mul_nonneg hk.1 hy) (by nlinarith)

/-- The sign-changing fourth and fifth pieces are treated using their true factors. -/
lemma note9_cubic_factor_nonneg (i : Fin 6) {x k : ℝ}
    (hx : x ∈ Icc (note9X i.castSucc) (note9X i.succ)) (hk : k ∈ Icc (0 : ℝ) 1) :
    0 ≤ k * note9F i x * (x * (x + 2) - k ^ 2 * note9F i x ^ 2 / 3) := by
  fin_cases i
  · change 0 ≤ k * 0 * (x * (x + 2) - k ^ 2 * 0 ^ 2 / 3)
    simp
  · have hx' : -4 ≤ x ∧ x ≤ -3 := by simpa [note9X] using hx
    change 0 ≤ k * ((x + 4) / 3) * (x * (x + 2) - k ^ 2 * ((x + 4) / 3) ^ 2 / 3)
    exact cubic_height_nonneg_of_base hk (by linarith [hx'.1])
      (by nlinarith [sq_nonneg (x + 3), hx'.2])
  · have hx' : -3 ≤ x ∧ x ≤ -7 / 3 := by simpa [note9X] using hx
    change 0 ≤ k * (1 / 3) * (x * (x + 2) - k ^ 2 * (1 / 3) ^ 2 / 3)
    exact cubic_height_nonneg_of_base hk (by norm_num)
      (by nlinarith [sq_nonneg (x + 7 / 3), hx'.2])
  · have hx' : -7 / 3 ≤ x ∧ x ≤ -1 := by simpa [note9X] using hx
    change 0 ≤ k * (-x - 2) * (x * (x + 2) - k ^ 2 * (-x - 2) ^ 2 / 3)
    by_cases he : x ≤ -2
    · have hh : 0 ≤ (x + 2) * (x - 1) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      exact cubic_height_nonneg_of_base hk (by linarith) (by nlinarith [hh])
    · have hg : x * (x + 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
        (by linarith [hx'.2]) (by linarith)
      have hb : x * (x + 2) - k ^ 2 * (-x - 2) ^ 2 / 3 ≤ 0 := by
        nlinarith [mul_nonneg (sq_nonneg k) (sq_nonneg (-x - 2))]
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos hk.1 (by linarith)) hb
  · have hx' : -1 ≤ x ∧ x ≤ 1 / 3 := by simpa [note9X] using hx
    change 0 ≤ k * x * (x * (x + 2) - k ^ 2 * x ^ 2 / 3)
    have hksq : k ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg hk.1 (sub_nonneg.mpr hk.2)]
    have hg : 0 ≤ 2 + x - k ^ 2 * x / 3 := by
      by_cases he : x ≤ 0
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) he, hx'.1]
      · nlinarith [mul_le_mul_of_nonneg_right hksq (by linarith : 0 ≤ x)]
    have hr := mul_nonneg (mul_nonneg hk.1 (sq_nonneg x)) hg
    convert hr using 1
    ring
  · have hx' : 1 / 3 ≤ x ∧ x ≤ 6 := by simpa [note9X] using hx
    change 0 ≤ k * ((6 - x) / 17) * (x * (x + 2) - k ^ 2 * ((6 - x) / 17) ^ 2 / 3)
    exact cubic_height_nonneg_of_base hk (by linarith [hx'.2])
      (by nlinarith [sq_nonneg x, hx'.1])

theorem note9Point_cubic_im_nonneg (i : Fin 6) (l : ℝ) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) : 0 ≤ (nativeCubic (note9Point i l p) 0).im := by
  rw [note9Point, cubic_height_im, note9Height_eq]
  exact note9_cubic_factor_nonneg i (note9Real_mem i hp) (contourWeight_mem l)

theorem note9Point_cubic_im_pos (i : Fin 6) {s : ℂ} (hs : s ∈ lowerContourDomain)
    (l : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    0 < (nativeCubic (note9Point i l p) s).im := by
  have he : nativeCubic (note9Point i l p) s = nativeCubic (note9Point i l p) 0 + s := by
    unfold nativeCubic
    ring
  rw [he, Complex.add_im]
  linarith [note9Point_cubic_im_nonneg i l hp, hs.1]

lemma note9Point_endpoints (i : Fin 6) (l : ℝ) :
    note9Point i l 0 = note9Vertex l i.castSucc ∧
      note9Point i l 1 = note9Vertex l i.succ := by
  simp [note9Point, note9Vertex, note9Real, note9Height]

/-- These are the literal Note9 reversegraph vertices, including the -6 base. -/
theorem note9_terminal_vertices : note9Vertex 1 =
    ![-6, -4, -3 + I / 3, (-7 + I) / 3, -1 - I, (1 + I) / 3, 6] := by
  funext i
  fin_cases i <;> norm_num [note9Vertex, note9X, note9Y, contourWeight_one] <;> ring

end WP.Analysis.PainleveNativeNote9Graph
