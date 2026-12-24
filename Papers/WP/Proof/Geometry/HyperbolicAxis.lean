import Papers.WP.Proof.Geometry.HyperbolicMetric
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.UnitInterval
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
Actual axial transformations of the Poincaré upper half plane and their
projection to the already constructed orbit surface. This candidate concerns
concrete matrices and maps; it does not assert classification of primitive
geodesics, finite length spectra, or any moduli-space identification.
-/

noncomputable section

open scoped UpperHalfPlane MatrixGroups
open Set

namespace WP.Geometry.HyperbolicModel.Axial

/-- A nonexpanding curve which preserves distances locally has its actual
metric variation equal to elapsed parameter time. The proof uses finite
subdivisions of the compact parameter interval, not a chosen length field. -/
theorem eVariationOn_eq_of_local_dist {X : Type*} [MetricSpace X] (f : ℝ → X)
    (hf : LipschitzWith 1 f)
    (hloc : ∀ t : ℝ, ∃ r > 0, ∀ s ∈ Metric.ball t r, ∀ u ∈ Metric.ball t r,
      dist (f s) (f u) = dist s u) (a b : ℝ) :
    eVariationOn f (Icc a b) = ENNReal.ofReal (b - a) := by
  apply le_antisymm
  · have h := hf.lipschitzOnWith.comp_eVariationOn_le
      (g := id) (s := Icc a b) (mapsTo_univ id _)
    simpa only [Function.comp_id, ENNReal.coe_one, one_mul, eVariationOn_id_Icc] using h
  · by_cases hab : a ≤ b
    · choose r hr hd using hloc
      let c (x : ℝ) : Set (Icc a b) :=
        Subtype.val ⁻¹' Metric.ball x (r x)
      have hcopen (x : ℝ) : IsOpen (c x) :=
        Metric.isOpen_ball.preimage continuous_subtype_val
      have hccover : univ ⊆ ⋃ x, c x := by
        intro x _
        exact mem_iUnion.mpr ⟨x, by simpa [c] using hr x⟩
      obtain ⟨t, ht0, htmono, ⟨m, htm⟩, htcover⟩ :=
        exists_monotone_Icc_subset_open_cover_Icc hab hcopen hccover
      have htstep (i : ℕ) :
          edist (f (t (i + 1))) (f (t i)) =
            ENNReal.ofReal ((t (i + 1) : ℝ) - t i) := by
        obtain ⟨x, hx⟩ := htcover i
        have hi : t i ∈ Icc (t i) (t (i + 1)) := ⟨le_rfl, htmono (Nat.le_succ i)⟩
        have hi' : t (i + 1) ∈ Icc (t i) (t (i + 1)) :=
          ⟨htmono (Nat.le_succ i), le_rfl⟩
        rw [edist_dist, hd x _ (hx hi') _ (hx hi), Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (show (t i : ℝ) ≤ t (i + 1) from
            htmono (Nat.le_succ i)))]
      calc
        ENNReal.ofReal (b - a) =
            ENNReal.ofReal (∑ i ∈ Finset.range m, ((t (i + 1) : ℝ) - t i)) := by
          rw [Finset.sum_range_sub (fun n => (t n : ℝ)) m, ht0, htm m le_rfl]
        _ = ∑ i ∈ Finset.range m, ENNReal.ofReal ((t (i + 1) : ℝ) - t i) :=
          ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr
            (show (t i : ℝ) ≤ t (i + 1) from htmono (Nat.le_succ i)))
        _ = ∑ i ∈ Finset.range m, edist (f (t (i + 1))) (f (t i)) := by
          simp_rw [htstep]
        _ ≤ eVariationOn f (Icc a b) := eVariationOn.sum_le (u := fun i => (t i : ℝ))
          (fun i j hij => htmono hij) (fun i => (t i).property)
    · simp [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (not_le.mp hab).le)]

/-- The actual imaginary-axis parametrization by hyperbolic arclength. -/
def axis (t : ℝ) : ℍ := UpperHalfPlane.mk ⟨0, Real.exp t⟩ (Real.exp_pos t)

theorem isometry_axis : Isometry axis := UpperHalfPlane.isometry_vertical_line 0

@[simp] theorem axis_im (t : ℝ) : (axis t).im = Real.exp t := rfl
@[simp] theorem axis_re (t : ℝ) : (axis t).re = 0 := rfl

/-- This determinant-one matrix acts by dilation by `exp L`, not `exp (L/2)`. -/
def diagonal (L : ℝ) : SL(2, ℝ) :=
  Matrix.SpecialLinearGroup.diag2 (Real.exp (L / 2)) (Real.exp_ne_zero _)

theorem diagonal_smul (L : ℝ) (z : ℍ) :
    diagonal L • z = (⟨Real.exp L, Real.exp_pos L⟩ : {x : ℝ // 0 < x}) • z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_pos_real_smul]
  norm_num [diagonal, Matrix.SpecialLinearGroup.diag2, Matrix.SpecialLinearGroup.diag2n,
    Matrix.diagonal_apply, div_inv_eq_mul, Complex.real_smul]
  rw [mul_right_comm, ← Complex.exp_add]
  congr 2
  ring

@[simp] theorem diagonal_smul_im (L : ℝ) (z : ℍ) :
    (diagonal L • z).im = Real.exp L * z.im := by
  rw [diagonal_smul, UpperHalfPlane.pos_real_im]

theorem diagonal_axis (L t : ℝ) : diagonal L • axis t = axis (t + L) := by
  rw [diagonal_smul]
  apply UpperHalfPlane.ext_re_im
  · simp only [UpperHalfPlane.pos_real_re, axis_re, mul_zero]
  · simp only [UpperHalfPlane.pos_real_im, axis_im, Real.exp_add, mul_comm]

/-- Translation length is computed from the actual Poincaré displacement. -/
def translationLength (g : SL(2, ℝ)) : ℝ := sInf (range fun z : ℍ => dist z (g • z))

theorem abs_le_diagonal_displacement (L : ℝ) (z : ℍ) :
    |L| ≤ dist z (diagonal L • z) := by
  have h := UpperHalfPlane.dist_log_im_le z (diagonal L • z)
  rw [diagonal_smul_im, Real.log_mul (Real.exp_ne_zero _) z.im_ne_zero,
    Real.log_exp, Real.dist_eq] at h
  have he : Real.log z.im - (L + Real.log z.im) = -L := by ring
  simpa only [he, abs_neg] using h

theorem diagonal_axis_displacement (L t : ℝ) :
    dist (axis t) (diagonal L • axis t) = |L| := by
  rw [diagonal_axis, isometry_axis.dist_eq, Real.dist_eq]
  simp

theorem translationLength_diagonal (L : ℝ) : translationLength (diagonal L) = |L| := by
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨axis 0, diagonal_axis_displacement L 0⟩
  · rintro _ ⟨z, rfl⟩
    exact abs_le_diagonal_displacement L z

/-- A conjugate axis is still an actual unit-speed hyperbolic line. -/
def conjugateAxis (h : SL(2, ℝ)) (t : ℝ) : ℍ := h • axis t

theorem isometry_conjugateAxis (h : SL(2, ℝ)) : Isometry (conjugateAxis h) :=
  (isometry_smul ℍ h).comp isometry_axis

theorem conjugate_axis (h : SL(2, ℝ)) (L t : ℝ) :
    (h * diagonal L * h⁻¹) • conjugateAxis h t = conjugateAxis h (t + L) := by
  simp only [conjugateAxis, mul_smul, inv_smul_smul, diagonal_axis]

theorem conjugate_displacement (g h : SL(2, ℝ)) (z : ℍ) :
    dist z ((h * g * h⁻¹) • z) = dist (h⁻¹ • z) (g • (h⁻¹ • z)) := by
  simpa only [mul_smul, smul_inv_smul] using
    (isometry_smul ℍ h).dist_eq (h⁻¹ • z) (g • (h⁻¹ • z))

theorem translationLength_conjugate (g h : SL(2, ℝ)) :
    translationLength (h * g * h⁻¹) = translationLength g := by
  unfold translationLength
  congr 1
  ext d
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨h⁻¹ • z, (conjugate_displacement g h z).symm⟩
  · rintro ⟨z, rfl⟩
    refine ⟨h • z, ?_⟩
    dsimp only
    rw [conjugate_displacement, inv_smul_smul]

theorem translationLength_inv (g : SL(2, ℝ)) :
    translationLength g⁻¹ = translationLength g := by
  unfold translationLength
  congr 1
  ext d
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨g⁻¹ • z, by simp only [smul_inv_smul, dist_comm]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨g • z, by simp only [inv_smul_smul, dist_comm]⟩

/-- The ineffective central sign does not change the actual action. This is
only a sign-invariance lemma, not a construction of a general PSL quotient. -/
theorem neg_smul (g : SL(2, ℝ)) (z : ℍ) : (-g) • z = g • z := by
  apply UpperHalfPlane.ext
  simp only [UpperHalfPlane.coe_specialLinearGroup_apply, Matrix.SpecialLinearGroup.coe_neg,
    Matrix.neg_apply, map_neg, Complex.ofReal_neg]
  rw [neg_mul, ← neg_add, neg_mul, ← neg_add]
  rw [neg_div, div_neg, neg_neg]

theorem translationLength_neg (g : SL(2, ℝ)) :
    translationLength (-g) = translationLength g := by
  simp only [translationLength, neg_smul]

theorem translationLength_conjugate_diagonal (h : SL(2, ℝ)) (L : ℝ) :
    translationLength (h * diagonal L * h⁻¹) = |L| := by
  rw [translationLength_conjugate, translationLength_diagonal]

/-- The factor of two relating matrix eigenvalues to physical hyperbolic
length is verified against the actual matrix trace. -/
theorem trace_diagonal (L : ℝ) :
    Matrix.trace (diagonal L).val = 2 * Real.cosh (L / 2) := by
  rw [Matrix.trace_fin_two]
  norm_num [diagonal, Matrix.SpecialLinearGroup.diag2, Matrix.SpecialLinearGroup.diag2n,
    Matrix.diagonal_apply, Real.cosh_eq, Real.exp_neg]
  ring

theorem trace_conjugate (g h : SL(2, ℝ)) :
    Matrix.trace (h * g * h⁻¹).val = Matrix.trace g.val := by
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  rw [Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]

theorem trace_conjugate_diagonal (h : SL(2, ℝ)) (L : ℝ) :
    Matrix.trace (h * diagonal L * h⁻¹).val =
      2 * Real.cosh (translationLength (h * diagonal L * h⁻¹) / 2) := by
  rw [trace_conjugate, trace_diagonal, translationLength_conjugate_diagonal,
    show |L| / 2 = |L / 2| by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)],
    Real.cosh_abs]

theorem translationLength_conjugate_diagonal_pos (h : SL(2, ℝ)) {L : ℝ} (hL : 0 < L) :
    0 < translationLength (h * diagonal L * h⁻¹) := by
  rw [translationLength_conjugate_diagonal, abs_of_pos hL]
  exact hL

namespace Quotient

open OrbitSurface

variable (Γ : Subgroup SL(2, ℝ))

/-- Projection of the concrete conjugate axis to the existing orbit quotient. -/
def axis (h : SL(2, ℝ)) (t : ℝ) : OrbitSurface Γ :=
  projection Γ (conjugateAxis h t)

theorem continuous_axis (h : SL(2, ℝ)) : Continuous (axis Γ h) :=
  (continuous_projection Γ).comp (isometry_conjugateAxis h).continuous

theorem periodic_axis (h : SL(2, ℝ)) (L : ℝ)
    (hmem : h * diagonal L * h⁻¹ ∈ Γ) : Function.Periodic (axis Γ h) L := by
  intro t
  change projection Γ (conjugateAxis h (t + L)) = _
  rw [← conjugate_axis]
  exact projection_smul Γ ⟨_, hmem⟩ (conjugateAxis h t)

/-- Descent to the actual parameter circle. This may traverse a primitive
curve more than once; no primitive or minimal-period assertion is made. -/
def closedAxis (h : SL(2, ℝ)) (L : ℝ) (hmem : h * diagonal L * h⁻¹ ∈ Γ) :
    AddCircle L → OrbitSurface Γ := (periodic_axis Γ h L hmem).lift

@[simp] theorem closedAxis_coe (h : SL(2, ℝ)) (L : ℝ)
    (hmem : h * diagonal L * h⁻¹ ∈ Γ) (t : ℝ) :
    closedAxis Γ h L hmem (t : AddCircle L) = axis Γ h t := rfl

theorem continuous_closedAxis (h : SL(2, ℝ)) (L : ℝ)
    (hmem : h * diagonal L * h⁻¹ ∈ Γ) : Continuous (closedAxis Γ h L hmem) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  exact continuous_axis Γ h

variable [DiscreteTopology Γ]

theorem dist_axis_le (h : SL(2, ℝ)) (s t : ℝ) :
    dist (axis Γ h s) (axis Γ h t) ≤ dist s t := by
  exact (dist_projection_le Γ _ _).trans_eq ((isometry_conjugateAxis h).dist_eq s t)

/-- Exact local unit-speed distances for the projected axis, using the same
quotient metric, not a new chosen metric. -/
theorem exists_local_dist_axis [IsCancelSMul Γ ℍ] (h : SL(2, ℝ)) (t : ℝ) :
    ∃ r > 0, ∀ s ∈ Metric.ball t r, ∀ u ∈ Metric.ball t r,
      dist (axis Γ h s) (axis Γ h u) = dist s u := by
  obtain ⟨r, hr, hi⟩ := exists_ball_projection_isometry Γ (conjugateAxis h t)
  refine ⟨r, hr, ?_⟩
  intro s hs u hu
  have hs' : conjugateAxis h s ∈ Metric.ball (conjugateAxis h t) r := by
    simpa only [Metric.mem_ball, (isometry_conjugateAxis h).dist_eq] using hs
  have hu' : conjugateAxis h u ∈ Metric.ball (conjugateAxis h t) r := by
    simpa only [Metric.mem_ball, (isometry_conjugateAxis h).dist_eq] using hu
  exact (hi.dist_eq ⟨_, hs'⟩ ⟨_, hu'⟩).trans ((isometry_conjugateAxis h).dist_eq s u)

/-- The actual arclength (metric variation) of every interval of the projected
axis is its elapsed parameter time, even when its endpoints coincide. -/
theorem eVariationOn_axis [IsCancelSMul Γ ℍ] (h : SL(2, ℝ)) (a b : ℝ) :
    eVariationOn (axis Γ h) (Icc a b) = ENNReal.ofReal (b - a) := by
  apply eVariationOn_eq_of_local_dist
  · exact LipschitzWith.of_dist_le_mul (by simpa using dist_axis_le Γ h)
  · exact exists_local_dist_axis Γ h

/-- A full traversal of the descended curve has physical length `L`. This
statement counts the traversal, and does not assert its period is minimal. -/
theorem eVariationOn_closedAxis [IsCancelSMul Γ ℍ] (h : SL(2, ℝ)) (L : ℝ)
    (hmem : h * diagonal L * h⁻¹ ∈ Γ) :
    eVariationOn (fun t : ℝ => closedAxis Γ h L hmem (t : AddCircle L)) (Icc 0 L) =
      ENNReal.ofReal L := by
  simpa only [closedAxis_coe, sub_zero] using eVariationOn_axis Γ h 0 L

/-- The length of this actual closed traversal agrees with the actual deck
transformation's translation length. Positivity is a normal geometric input;
primitivity of the deck element is deliberately not inferred from it. -/
theorem closedAxis_length_eq_translationLength [IsCancelSMul Γ ℍ] (h : SL(2, ℝ))
    (L : ℝ) (hL : 0 ≤ L) (hmem : h * diagonal L * h⁻¹ ∈ Γ) :
    (eVariationOn (fun t : ℝ => closedAxis Γ h L hmem (t : AddCircle L))
      (Icc 0 L)).toReal = translationLength (h * diagonal L * h⁻¹) := by
  rw [eVariationOn_closedAxis, ENNReal.toReal_ofReal hL,
    translationLength_conjugate_diagonal, abs_of_nonneg hL]

end Quotient

end WP.Geometry.HyperbolicModel.Axial
