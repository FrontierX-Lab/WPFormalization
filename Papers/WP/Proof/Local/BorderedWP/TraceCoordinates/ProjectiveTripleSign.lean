import Papers.WP.Proof.Geometry.DeterminantGeometry
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo

/-! The sign of a peripheral lift triple is a projective separation invariant. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open scoped MatrixGroups
open Matrix WP.Geometry.EuclideanConvexFan

namespace WP.V5.Local.BorderedWP.TraceCoordinates

abbrev PlaneVector := Fin 2 → ℝ

def detPair (v w : PlaneVector) : ℝ := v 0 * w 1 - v 1 * w 0

private theorem detPair_smul_left (t : ℝ) (v w : PlaneVector) :
    detPair (t • v) w = t * detPair v w := by
  simp [detPair]
  ring

private theorem detPair_smul_right (t : ℝ) (v w : PlaneVector) :
    detPair v (t • w) = t * detPair v w := by
  simp [detPair]
  ring

private theorem detPair_apply (A : SL(2,ℝ)) (v w : PlaneVector) :
    detPair (A.val.mulVec v) (A.val.mulVec w) = detPair v w := by
  have h := A.property
  rw [Matrix.det_fin_two] at h
  simp only [detPair, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (v 0 * w 1 - v 1 * w 0) * h

/-- Use the complex unit circle to realize real projective lines as ideal points. -/
def projectiveCirclePoint (v : PlaneVector) : ℂ :=
  ⟨(v 0 ^ 2 - v 1 ^ 2) / (v 0 ^ 2 + v 1 ^ 2), (-2 * v 0 * v 1) / (v 0 ^ 2 + v 1 ^ 2)⟩

private theorem vNormSq_pos {v : PlaneVector} (hv : v ≠ 0) : 0 < v 0 ^ 2 + v 1 ^ 2 := by
  have hd : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! h
    apply hv
    funext i
    fin_cases i
    · exact h.1
    · exact h.2
  rcases hd with h | h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)

private theorem orient_projectiveCirclePoint (a b c : PlaneVector)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    orient (projectiveCirclePoint a) (projectiveCirclePoint b) (projectiveCirclePoint c) =
      -4 * detPair a b * detPair a c * detPair b c /
      ((a 0 ^ 2 + a 1 ^ 2) * (b 0 ^ 2 + b 1 ^ 2) * (c 0 ^ 2 + c 1 ^ 2)) := by
  simp only [orient, cross, Complex.sub_re, Complex.sub_im, projectiveCirclePoint, detPair]
  field_simp [(vNormSq_pos ha).ne', (vNormSq_pos hb).ne', (vNormSq_pos hc).ne']
  ring

/-- The two ideal orientation tests express the sign of separation by two fixed lines. -/
theorem projective_separation_negative (a b c d : PlaneVector)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hab : detPair a b ≠ 0) :
    orient (projectiveCirclePoint a) (projectiveCirclePoint b) (projectiveCirclePoint c) *
      orient (projectiveCirclePoint a) (projectiveCirclePoint b) (projectiveCirclePoint d) < 0 ↔
    detPair a d * detPair a c * detPair b d * detPair b c < 0 := by
  have hD := mul_pos (mul_pos (mul_pos (vNormSq_pos ha) (vNormSq_pos hb)) (vNormSq_pos hc))
    (mul_pos (mul_pos (vNormSq_pos ha) (vNormSq_pos hb)) (vNormSq_pos hd))
  rw [orient_projectiveCirclePoint a b c ha hb hc, orient_projectiveCirclePoint a b d ha hb hd,
    div_mul_div_comm, div_lt_iff₀ hD, zero_mul]
  have h :
      -4 * detPair a b * detPair a c * detPair b c * (-4 * detPair a b * detPair a d * detPair b d) =
      (16 * (detPair a b)^2) * (detPair a d * detPair a c * detPair b d * detPair b c) := by
    ring
  rw [h]
  have hP : 0 < 16 * (detPair a b)^2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hab)
  constructor
  · intro hh
    by_contra hn
    exact hh.not_ge (mul_nonneg hP.le (le_of_not_gt hn))
  · exact mul_neg_of_pos_of_neg hP

/-- Canonical positive eigenvectors on three peripheral fixed lines detect
the central sign of their SL product from the four ideal points. -/
theorem central_sign_eq_projective_separation
    (A B C : SL(2,ℝ)) (a b c : PlaneVector) (α β γ ε : ℝ)
    (hA : A.val.mulVec a = α • a) (hB : B.val.mulVec b = β • b)
    (hC : C.val.mulVec c = γ • c)
    (hProduct : ((A * B * C : SL(2,ℝ)).val) = ε • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    (β * γ) * (detPair a (B.val.mulVec c) * detPair a c *
      detPair b (B.val.mulVec c) * detPair b c) =
      (α * ε) * (detPair a c)^2 * (detPair b c)^2 := by
  let d := B.val.mulVec c
  have h0 := detPair_apply A a d
  rw [hA, detPair_smul_left] at h0
  have h1 := detPair_apply B b c
  rw [hB, detPair_smul_left] at h1
  have h2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M.mulVec c) hProduct
  change ((A.val * B.val) * C.val).mulVec c = (ε • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec c at h2
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hC, Matrix.mulVec_smul,
    Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
  have h3 := congrArg (detPair a) h2
  rw [detPair_smul_right, detPair_smul_right] at h3
  have h4 : γ * detPair a d = α * ε * detPair a c := by
    calc
      _ = α * (γ * detPair a (A.val.mulVec d)) := by rw [← h0]; ring
      _ = _ := by rw [h3]; ring
  change (β * γ) * (detPair a d * detPair a c * detPair b d * detPair b c) = _
  calc
    _ = (γ * detPair a d) * (β * detPair b d) * detPair a c * detPair b c := by ring
    _ = _ := by rw [h4, h1]; ring

/-- The sign test is invariant under simultaneously applying any real SL matrix. -/
def lineSeparation (a b c d : PlaneVector) : ℝ :=
  detPair a d * detPair a c * detPair b d * detPair b c

theorem lineSeparation_apply (A : SL(2,ℝ)) (a b c d : PlaneVector) :
    lineSeparation (A.val.mulVec a) (A.val.mulVec b) (A.val.mulVec c) (A.val.mulVec d) =
      lineSeparation a b c d := by
  simp only [lineSeparation, detPair_apply]

theorem detPair_swap (v w : PlaneVector) : detPair w v = -detPair v w := by
  simp [detPair]
  ring

private theorem detPair_plucker (a b c d : PlaneVector) :
    detPair a b * detPair c d + detPair a d * detPair b c = detPair a c * detPair b d := by
  simp [detPair]
  ring

/-- When the first pairing alternates, the other two pairings lie on the same side. -/
theorem other_pairings_positive (a b c d : PlaneVector) (h : lineSeparation a b c d < 0) :
    0 < lineSeparation a c b d ∧ 0 < lineSeparation a d b c := by
  let x := detPair a b * detPair c d
  let y := detPair a c * detPair b d
  let z := detPair a d * detPair b c
  have hP : x + z = y := detPair_plucker a b c d
  have h1 : lineSeparation a b c d = y*z := by
    dsimp [lineSeparation,y,z]
    ring
  have h2 : lineSeparation a c b d = -(x*z) := by
    dsimp [lineSeparation,x,z]
    rw [detPair_swap b c]
    ring
  have h3 : lineSeparation a d b c = x*y := by
    dsimp [lineSeparation,x,y]
    rw [detPair_swap c d, detPair_swap b d]
    ring
  rw [h1] at h
  rw [h2,h3]
  rcases mul_neg_iff.mp h with ⟨hy,hz⟩ | ⟨hy,hz⟩
  · have hx : 0 < x := by linarith
    exact ⟨neg_pos.mpr (mul_neg_of_pos_of_neg hx hz),mul_pos hx hy⟩
  · have hx : x < 0 := by linarith
    exact ⟨neg_pos.mpr (mul_neg_of_neg_of_pos hx hz),mul_pos_of_neg_of_neg hx hy⟩

/-- Exactly one of the three pairings of four distinct projective lines alternates. -/
theorem some_pairing_negative (a b c d : PlaneVector)
    (hab : detPair a b ≠ 0) (hac : detPair a c ≠ 0) (had : detPair a d ≠ 0)
    (hbc : detPair b c ≠ 0) (hbd : detPair b d ≠ 0) (hcd : detPair c d ≠ 0) :
    lineSeparation a b c d < 0 ∨ lineSeparation a c b d < 0 ∨ lineSeparation a d b c < 0 := by
  by_contra! h
  have he : lineSeparation a b c d * lineSeparation a c b d * lineSeparation a d b c =
      -(detPair a b * detPair a c * detPair a d * detPair b c * detPair b d * detPair c d)^2 := by
    simp only [lineSeparation, detPair_swap c d, detPair_swap b d, detPair_swap b c]
    ring
  have hp := sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero hab hac) had) hbc) hbd) hcd)
  have hN := mul_nonneg (mul_nonneg h.1 h.2.1) h.2.2
  linarith only [he,hp,hN]

theorem projectiveCirclePoint_ne_of_detPair {a b : PlaneVector} (h : detPair a b ≠ 0) :
    projectiveCirclePoint a ≠ projectiveCirclePoint b := by
  have ha : a ≠ 0 := by intro h₀; apply h; simp [h₀,detPair]
  have hb : b ≠ 0 := by intro h₀; apply h; simp [h₀,detPair]
  intro hEq
  have hDist : Complex.normSq (projectiveCirclePoint a - projectiveCirclePoint b) =
      4*(detPair a b)^2 / ((a 0 ^ 2 + a 1 ^ 2) * (b 0 ^ 2 + b 1 ^ 2)) := by
    simp only [projectiveCirclePoint, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, detPair]
    field_simp [(vNormSq_pos ha).ne', (vNormSq_pos hb).ne']
    ring
  rw [hEq,sub_self,Complex.normSq_zero] at hDist
  have hp := div_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_ne_zero h))
    (mul_pos (vNormSq_pos ha) (vNormSq_pos hb))
  linarith

theorem mulVec_ne_zero (P : SL(2,ℝ)) {x : PlaneVector} (hx : x ≠ 0) :
    P.val.mulVec x ≠ 0 := by
  intro he
  apply hx
  have h := congrArg (fun v => P⁻¹.val.mulVec v) he
  rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec] at h
  have hI := congrArg Subtype.val (inv_mul_cancel P)
  change P⁻¹.val * P.val = 1 at hI
  rwa [hI, Matrix.one_mulVec] at h

/-- Put two distinct projective lines at the two real ends of a common disk frame. -/
def separationFrame (a b : PlaneVector) (h : detPair a b ≠ 0) : SL(2,ℝ) :=
  ⟨!![-a 1 / detPair a b, a 0 / detPair a b; -b 1, b 0], by
    rw [Matrix.det_fin_two]
    change (-a 1 / detPair a b) * b 0 - (a 0 / detPair a b) * (-b 1) = 1
    field_simp [h]
    simp only [detPair]
    ring⟩

theorem separationFrame_apply_left (a b : PlaneVector) (h : detPair a b ≠ 0) :
    (separationFrame a b h).val.mulVec a = ![0,-detPair a b] := by
  ext i
  fin_cases i
  · simp only [separationFrame, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change (-a 1 / detPair a b) * a 0 + (a 0 / detPair a b) * a 1 = 0
    field_simp [h]
    ring
  · simp only [separationFrame, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change -b 1 * a 0 + b 0 * a 1 = -detPair a b
    simp only [detPair]
    ring

theorem separationFrame_apply_right (a b : PlaneVector) (h : detPair a b ≠ 0) :
    (separationFrame a b h).val.mulVec b = ![1,0] := by
  ext i
  fin_cases i
  · simp only [separationFrame, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change (-a 1 / detPair a b) * b 0 + (a 0 / detPair a b) * b 1 = 1
    field_simp [h]
    simp only [detPair]
    ring
  · simp only [separationFrame, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change -b 1 * b 0 + b 0 * b 1 = 0
    ring

theorem separationFrame_point_left (a b : PlaneVector) (h : detPair a b ≠ 0) :
    projectiveCirclePoint ((separationFrame a b h).val.mulVec a) = -1 := by
  rw [separationFrame_apply_left]
  apply Complex.ext
  · change (0 ^ 2 - (-detPair a b)^2) / (0 ^ 2 + (-detPair a b)^2) = (-1 : ℂ).re
    rw [Complex.neg_re, Complex.one_re]
    field_simp [h]
    ring
  · simp [projectiveCirclePoint]

theorem separationFrame_point_right (a b : PlaneVector) (h : detPair a b ≠ 0) :
    projectiveCirclePoint ((separationFrame a b h).val.mulVec b) = 1 := by
  rw [separationFrame_apply_right]
  apply Complex.ext <;> norm_num [projectiveCirclePoint]

/-- In the frame determined by the first two lines, separation is ordinary disk alternation. -/
theorem separationFrame_alternating (a b c d : PlaneVector) (h : detPair a b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) :
    (projectiveCirclePoint ((separationFrame a b h).val.mulVec c)).im *
      (projectiveCirclePoint ((separationFrame a b h).val.mulVec d)).im < 0 ↔
    lineSeparation a b c d < 0 := by
  let P := separationFrame a b h
  have ha : a ≠ 0 := by intro he; exact h (by simp [he,detPair])
  have hb : b ≠ 0 := by intro he; exact h (by simp [he,detPair])
  have hS := projective_separation_negative (P.val.mulVec a) (P.val.mulVec b)
    (P.val.mulVec c) (P.val.mulVec d) (mulVec_ne_zero P ha) (mulVec_ne_zero P hb)
    (mulVec_ne_zero P hc) (mulVec_ne_zero P hd) (by rwa [detPair_apply])
  rw [separationFrame_point_left, separationFrame_point_right] at hS
  have hOrient (z : ℂ) : orient (-1) 1 z = 2 * z.im := by
    unfold orient cross
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im]
    ring
  rw [hOrient,hOrient] at hS
  have hR : detPair (P.val.mulVec a) (P.val.mulVec d) * detPair (P.val.mulVec a) (P.val.mulVec c) *
      detPair (P.val.mulVec b) (P.val.mulVec d) * detPair (P.val.mulVec b) (P.val.mulVec c) =
      lineSeparation a b c d := lineSeparation_apply P a b c d
  rw [hR] at hS
  let x := (projectiveCirclePoint (P.val.mulVec c)).im
  let y := (projectiveCirclePoint (P.val.mulVec d)).im
  change 2*x * (2*y) < 0 ↔ _ at hS
  change x*y < 0 ↔ _
  rw [show 2*x*(2*y) = 4*(x*y) by ring] at hS
  constructor
  · exact fun hh => hS.mp (mul_neg_of_pos_of_neg (by norm_num) hh)
  · intro hh
    have hN := hS.mpr hh
    by_contra! hp
    exact hN.not_ge (mul_nonneg (by norm_num) hp)

theorem projectiveCirclePoint_norm {v : PlaneVector} (h : v ≠ 0) :
    ‖projectiveCirclePoint v‖ = 1 := by
  have hD := vNormSq_pos h
  have he : Complex.normSq (projectiveCirclePoint v) = 1 := by
    simp only [projectiveCirclePoint, Complex.normSq_apply]
    field_simp [hD.ne']
    ring
  rw [Complex.normSq_eq_norm_sq] at he
  nlinarith [norm_nonneg (projectiveCirclePoint v)]

theorem projective_orientation_ne_zero (a b c : PlaneVector)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : detPair a b ≠ 0) (hac : detPair a c ≠ 0) (hbc : detPair b c ≠ 0) :
    orient (projectiveCirclePoint a) (projectiveCirclePoint b) (projectiveCirclePoint c) ≠ 0 := by
  rw [orient_projectiveCirclePoint a b c ha hb hc]
  apply div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hab) hac) hbc)
  exact (mul_pos (mul_pos (vNormSq_pos ha) (vNormSq_pos hb)) (vNormSq_pos hc)).ne'

theorem projective_same_side_positive (a b c d : PlaneVector)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hab : detPair a b ≠ 0) (hac : detPair a c ≠ 0) (had : detPair a d ≠ 0)
    (hbc : detPair b c ≠ 0) (hbd : detPair b d ≠ 0) (h : 0 < lineSeparation a b c d) :
    0 < orient (projectiveCirclePoint a) (projectiveCirclePoint b) (projectiveCirclePoint c) *
      orient (projectiveCirclePoint a) (projectiveCirclePoint b) (projectiveCirclePoint d) := by
  have hN := mul_ne_zero (projective_orientation_ne_zero a b c ha hb hc hab hac hbc)
    (projective_orientation_ne_zero a b d ha hb hd hab had hbd)
  by_contra! he
  exact h.not_ge ((projective_separation_negative a b c d ha hb hc hd hab).mp
    (lt_of_le_of_ne he hN)).le

#print axioms projective_separation_negative
#print axioms central_sign_eq_projective_separation

end WP.V5.Local.BorderedWP.TraceCoordinates
