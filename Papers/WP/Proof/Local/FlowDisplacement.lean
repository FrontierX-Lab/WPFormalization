import Papers.WP.Proof.Local.FlowBoxes

/-! The length of a deck transformation measured at the imaginary unit.
The two compact end factors in the triangular charts cost bounded length. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Topology Filter
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.ConformalWitness.Hopf
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FrameRight
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicCollar
open scoped Pointwise

def radius (g : PSL2) : ℝ := dist UpperHalfPlane.I (g • UpperHalfPlane.I)

theorem radius_nonneg (g : PSL2) : 0 ≤ radius g := dist_nonneg

theorem radius_mul (g h : PSL2) : radius (g * h) ≤ radius g + radius h := by
  unfold radius
  rw [mul_smul]
  exact (dist_triangle _ (g • UpperHalfPlane.I) _).trans (by
    rw [(isometry_smul ℍ g).dist_eq UpperHalfPlane.I (h • UpperHalfPlane.I)])

theorem radius_inv (g : PSL2) : radius g⁻¹ = radius g := by
  unfold radius
  rw [← (isometry_smul ℍ g).dist_eq UpperHalfPlane.I (g⁻¹ • UpperHalfPlane.I),
    smul_inv_smul, dist_comm]

theorem radius_motion (t : ℝ) : radius (motion t) = |t| := by
  have h : axis 0 = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext_re_im <;> simp [axis]
  rw [radius, motion, WP.V5.RootedHolonomy.psl_mk_smul, ← h, diagonal_axis, zero_add,
    isometry_axis.dist_eq, Real.dist_eq, zero_sub, abs_neg]

theorem motion_neg (t : ℝ) : motion (-t) = (motion t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← motion_add, neg_add_cancel, motion_zero])

theorem radius_bound {K : Set PSL2} (hk : IsCompact K) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ K, radius x ≤ R := by
  have hc : Continuous radius :=
    continuous_const.dist (continuous_id.smul continuous_const)
  obtain ⟨R,h⟩ := hk.bddAbove_image hc.continuousOn
  exact ⟨max 1 R, by positivity, fun x hx => (h (mem_image_of_mem _ hx)).trans (le_max_right _ _)⟩

theorem radius_finite (Γ : SurfaceGroup) (R : ℝ) :
    {g : Deck Γ | radius g ≤ R}.Finite := by
  apply (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Deck Γ)
    (isCompact_singleton (x := UpperHalfPlane.I)) (isCompact_closedBall UpperHalfPlane.I R)).subset
  intro g hg
  exact ⟨g • UpperHalfPlane.I, mem_image_of_mem _ (mem_singleton _),
    Metric.mem_closedBall.mpr ((dist_comm _ _).le.trans hg)⟩

theorem radius_end_error (a b : PSL2) (t : ℝ) :
    |radius (a * motion t * b) - abs t| ≤ radius a + radius b := by
  have he := radius_mul (a⁻¹ * (a * motion t * b)) b⁻¹
  rw [← mul_assoc a⁻¹, inv_mul_cancel_left, mul_inv_cancel_right,
    radius_motion, radius_inv] at he
  have hh := radius_mul a⁻¹ (a * motion t * b)
  rw [← mul_assoc a⁻¹, inv_mul_cancel_left, radius_inv] at hh
  have hi := radius_mul a (motion t)
  rw [radius_motion] at hi
  exact abs_le.mpr ⟨by linarith, by linarith [radius_mul (a * motion t) b]⟩

theorem window_error {K : Set PSL2} {R : ℝ} (hr : ∀ z ∈ K, radius z ≤ R)
    {x g : PSL2} {t : ℝ} (hx : x ∈ window K g t) :
    |radius g - abs t| ≤ 2 * R := by
  have h := radius_end_error x (g⁻¹ * x * motion t)⁻¹ t
  rw [radius_inv] at h
  have e : x * motion t * (g⁻¹ * x * motion t)⁻¹ = g := by group
  rw [e] at h
  exact h.trans (by linarith [hr _ hx.1, hr _ hx.2])

end WP.V5.Local.ConformalWitness.Hopf
