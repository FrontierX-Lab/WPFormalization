import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedStripVerticalArea
import Papers.WP.Proof.Geometry.SemiIdealArea

/-! Finite contour windows can also be computed by their actual red
semicircle segments. The single-arc sum uses the invariant original area
and permits the ideal endpoints of the arcs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Set MeasureTheory
open scoped UpperHalfPlane ENNReal

namespace WP.V5.Brownian.BC
open WP.Geometry.HyperbolicGaussBonnet

/-- The height function of the actual red semicircle in its upper chart. -/
def redArcBottom (c R x : ℝ) : ℝ := Real.sqrt (R^2 - (x-c)^2)

/-- The abscissa window between the two vertical lines of the red arc. -/
def redArcAbscissas (c R a b : ℝ) : Set ℝ := Ioo (c+R*Real.cos b) (c+R*Real.cos a)

private theorem redArc_square_pos (c R a b : ℝ) (hR : 0 < R) {x : ℝ}
    (hx : x ∈ redArcAbscissas c R a b) : 0 < R^2 - (x-c)^2 := by
  have hL := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos b) hR.le
  have hU := mul_le_mul_of_nonneg_left (Real.cos_le_one a) hR.le
  have hxL := hx.1
  have hxU := hx.2
  change c+R*Real.cos b < x at hxL
  change x < c+R*Real.cos a at hxU
  have h₁ : 0 < R + (x-c) := by linarith
  have h₂ : 0 < R - (x-c) := by linarith
  nlinarith [mul_pos h₁ h₂]

/-- The developed vertical strip above one red circular arc is exactly
the original semi-ideal triangle cut by its abscissa endpoints. -/
theorem developedAbove_redArc_eq (c R a b : ℝ) (hR : 0 < R) :
    developedAbove (redArcBottom c R) (redArcAbscissas c R a b) 0 = semiIdealTriangle c R a b := by
  ext z
  simp only [developedAbove,semiIdealTriangle,mem_ofPred_eq,redArcAbscissas,mem_Ioo,
    Real.exp_zero,mul_one,← and_assoc]
  apply and_congr_right
  intro hz
  have hsq := Real.sq_sqrt (redArc_square_pos c R a b hR hz).le
  have hpos : 0 ≤ redArcBottom c R z.re := Real.sqrt_nonneg _
  change (redArcBottom c R z.re)^2 = R^2 - (z.re-c)^2 at hsq
  constructor
  · intro hd
    nlinarith [sq_lt_sq' (by linarith [z.im_pos]) hd]
  · intro hd
    by_contra! hnot
    nlinarith [sq_le_sq' (by linarith [z.im_pos]) hnot]

/-- The exact area on a genuine red contour arc is its difference of
angles, multiplied by the vertical exponential tail. -/
theorem volume_developed_redArc (c R a b u : ℝ) (hR : 0 < R)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    volume (developedAbove (redArcBottom c R) (redArcAbscissas c R a b) u) =
      ENNReal.ofReal (Real.exp (-u)) * ENNReal.ofReal (b-a) := by
  have h : Measurable (redArcBottom c R) := by unfold redArcBottom; fun_prop
  have hS : MeasurableSet (redArcAbscissas c R a b) := measurableSet_Ioo
  rw [volume_developedAbove_tail (redArcBottom c R) (redArcAbscissas c R a b) u h hS
    (fun _ hx => Real.sqrt_pos.mpr (redArc_square_pos c R a b hR hx)),
    developedAbove_redArc_eq c R a b hR,volume_semiIdealTriangle c R a b hR ha hab hb]

/-- A finite window of disjoint red arcs has the sum of its exact
geometric angular widths. This is the literal Poincare area upstairs. -/
theorem volume_developed_redArc_windows {m : ℕ} (c R a b : Fin m → ℝ) (u : ℝ)
    (hR : ∀ i, 0 < R i) (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i)
    (hb : ∀ i, b i ≤ Real.pi)
    (hDis : Pairwise (fun i j => Disjoint (redArcAbscissas (c i) (R i) (a i) (b i))
      (redArcAbscissas (c j) (R j) (a j) (b j)))) :
    volume (⋃ i, developedAbove (redArcBottom (c i) (R i)) (redArcAbscissas (c i) (R i) (a i) (b i)) u) =
      ENNReal.ofReal (Real.exp (-u)) * ∑ i, ENNReal.ofReal (b i-a i) := by
  let arc i := developedAbove (redArcBottom (c i) (R i)) (redArcAbscissas (c i) (R i) (a i) (b i)) u
  have hSlices : Pairwise (fun i j => Disjoint (arc i) (arc j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp (hDis hij) hi.1 hj.1
  have hM (i : Fin m) : MeasurableSet (arc i) := measurableSet_developedAbove
    (bottom := redArcBottom (c i) (R i)) (S := redArcAbscissas (c i) (R i) (a i) (b i))
    (by unfold redArcBottom; fun_prop) measurableSet_Ioo u
  change volume (⋃ i, arc i) = _
  rw [measure_iUnion hSlices hM,tsum_fintype]
  dsimp only [arc]
  simp_rw [volume_developed_redArc _ _ _ _ _ (hR _) (ha _) (hab _) (hb _),Finset.mul_sum]

end WP.V5.Brownian.BC
