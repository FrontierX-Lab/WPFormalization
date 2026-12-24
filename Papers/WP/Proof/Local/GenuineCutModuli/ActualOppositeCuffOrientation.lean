import Papers.WP.Proof.Local.GenuineCutModuli.ActualCuffLiftedPhase
import Papers.WP.Proof.Geometry.ActualNativeCollarCover.ActualCallerRadialSign

/-! Opposite chambers of an actual cut reverse both transverse signs.
Thus their oriented physical axis comparisons have identical slope signs. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

open Set Metric Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicModel.Axial
open WP.V5.Stage1.FermiCollar WP.V5.Local.FN

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (F : Finset (Classes.Primitive Γ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
    (Ico 0 (Classes.length Γ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
  (c : Classes.Primitive Γ) (hc : c ∈ F) (δ : Γ)

local notation "P" => actualCutLiftFrame Γ c δ
local notation "E" => actualCutLiftFermiChart Γ c δ

omit [DiscreteTopology Γ] in
/-- The actual signed radial coordinate agrees in sign with the real
position in its original SL frame. -/
theorem actual_cuff_frame_radial_sign (x : ℍ) :
    (0 < ((E) x).1 ↔ 0 < ((P)⁻¹ • x).re) ∧
    (((E) x).1 < 0 ↔ ((P)⁻¹ • x).re < 0) := by
  have hX := actualCutLiftFermiChart_symm_frame Γ c δ ((E) x)
  rw [Homeomorph.symm_apply_apply] at hX
  have hF : (P)⁻¹ • x = fermiPoint ((E) x).1 (Classes.length Γ c * ((E) x).2) := by
    conv_lhs => rw [hX]
    exact inv_smul_smul _ _
  rw [hF]
  let r := ((E) x).1
  let s := Classes.length Γ c * ((E) x).2
  change (0 < r ↔ 0 < Real.exp s * Real.sinh r / Real.cosh r) ∧
    (r < 0 ↔ Real.exp s * Real.sinh r / Real.cosh r < 0)
  have hNeg : Real.exp s * Real.sinh r < 0 ↔ Real.sinh r < 0 := by
    simpa only [mul_zero] using
      (mul_lt_mul_iff_of_pos_left (Real.exp_pos s) :
        Real.exp s * Real.sinh r < Real.exp s * 0 ↔ Real.sinh r < 0)
  rw [div_pos_iff_of_pos_right (Real.cosh_pos r), div_lt_iff₀ (Real.cosh_pos r),zero_mul,
    mul_pos_iff_of_pos_left (Real.exp_pos s),hNeg,Real.sinh_pos_iff,Real.sinh_neg_iff]
  exact ⟨Iff.rfl,Iff.rfl⟩

include hs hd hc

/-- Two distinct actual chambers incident to the same genuine cut line
have strictly opposite sides in its same actual frame. -/
theorem actual_opposite_cut_chambers_frame_sign
    (z₀ z₁ : ℍ)
    (hDistinct : cutComponent Γ F z₀ ≠ cutComponent Γ F z₁)
    (hFront₀ : axisLift Γ c δ ⊆ frontier (pieceDomain Γ F z₀))
    (hFront₁ : axisLift Γ c δ ⊆ frontier (pieceDomain Γ F z₁)) :
    ∀ x₀ ∈ cutComponent Γ F z₀, ∀ x₁ ∈ cutComponent Γ F z₁,
      ((P)⁻¹ • x₀).re * ((P)⁻¹ • x₁).re < 0 := by
  let w := Real.arsinh (1 / Real.sinh (Classes.length Γ c / 2))
  let R := w/2
  have hw : 0 < w := Real.arsinh_pos_iff.mpr
    (one_div_pos.mpr (Real.sinh_pos_iff.mpr (by linarith [Classes.length_pos Γ c])))
  have hR : 0 < R := half_pos hw
  have hRw : R ≤ w := (half_lt_self hw).le
  have h₀ := actual_lift_boundary_inward_half Γ F hs hd c hc δ z₀ hFront₀ R hR hRw
  have h₁ := actual_lift_boundary_inward_half Γ F hs hd c hc δ z₁ hFront₁ R hR hRw
  have hDis : Disjoint (cutComponent Γ F z₀) (cutComponent Γ F z₁) := by
    apply Set.disjoint_left.mpr
    intro x hx₀ hx₁
    exact hDistinct ((cutComponent_eq_of_mem Γ F z₀ x hx₀).trans
      (cutComponent_eq_of_mem Γ F z₁ x hx₁).symm)
  have hRad (r : ℝ) : ((E) ((E).symm (r,0))).1 = r :=
    congrArg Prod.fst ((E).apply_symm_apply (r,0))
  have hPos (z : ℍ) (hz : (E).symm (R/2,0) ∈ cutComponent Γ F z)
      (x : ℍ) (hx : x ∈ cutComponent Γ F z) : 0 < ((P)⁻¹ • x).re := by
    apply (actual_cuff_frame_radial_sign Γ c δ x).1.mp
    have hNonneg := actual_closed_caller_radial_nonneg Γ F z c hc δ _ hz
      (by rw [hRad]; linarith) x (subset_closure hx)
    exact hNonneg.lt_of_ne (actual_caller_radial_ne_zero Γ F z c hc δ x hx).symm
  have hNeg (z : ℍ) (hz : (E).symm (-R/2,0) ∈ cutComponent Γ F z)
      (x : ℍ) (hx : x ∈ cutComponent Γ F z) : ((P)⁻¹ • x).re < 0 := by
    apply (actual_cuff_frame_radial_sign Γ c δ x).2.mp
    have hNonpos := actual_closed_caller_radial_nonpos Γ F z c hc δ _ hz
      (by rw [hRad]; linarith) x (subset_closure hx)
    exact hNonpos.lt_of_ne (actual_caller_radial_ne_zero Γ F z c hc δ x hx)
  intro x₀ hx₀ x₁ hx₁
  rcases h₀ with ⟨h₀,_⟩ | ⟨h₀,_⟩ <;> rcases h₁ with ⟨h₁,_⟩ | ⟨h₁,_⟩
  · exact (Set.disjoint_left.mp hDis h₀ h₁).elim
  · exact mul_neg_of_pos_of_neg (hPos z₀ h₀ x₀ hx₀) (hNeg z₁ h₁ x₁ hx₁)
  · exact mul_neg_of_neg_of_pos (hNeg z₀ h₀ x₀ hx₀) (hPos z₁ h₁ x₁ hx₁)
  · exact (Set.disjoint_left.mp hDis h₀ h₁).elim

variable (Λ : Subgroup SL(2, ℝ)) [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]
  (F' : Finset (Classes.Primitive Λ))
  (hs' : ∀ c ∈ F', InjOn (OrbitSurface.projection Λ ∘ (Classes.representative Λ c).axis)
    (Ico 0 (Classes.length Λ c)))
  (hd' : ∀ c ∈ F', ∀ d ∈ F', c ≠ d → Disjoint (Classes.trace Λ c) (Classes.trace Λ d))
  (c' : Classes.Primitive Λ) (hc' : c' ∈ F') (δ' : Λ)

local notation "Q" => actualCutLiftFrame Λ c' δ'

include hs' hd' hc'

/-- Two oriented lifted comparisons between the actual incidences of two
genuine seams have the same physical angular sign independently of phase. -/
theorem actual_oriented_opposite_cut_slopes_same_sign
    (z₀ z₁ w₀ w₁ : ℍ) (hz₀ : z₀ ∈ cutOpen Γ F) (hz₁ : z₁ ∈ cutOpen Γ F)
    (hDistinct : cutComponent Γ F z₀ ≠ cutComponent Γ F z₁)
    (hDistinct' : cutComponent Λ F' w₀ ≠ cutComponent Λ F' w₁)
    (hFront₀ : axisLift Γ c δ ⊆ frontier (pieceDomain Γ F z₀))
    (hFront₁ : axisLift Γ c δ ⊆ frontier (pieceDomain Γ F z₁))
    (hFront₀' : axisLift Λ c' δ' ⊆ frontier (pieceDomain Λ F' w₀))
    (hFront₁' : axisLift Λ c' δ' ⊆ frontier (pieceDomain Λ F' w₁))
    (H₀ H₁ : ℍ ≃ₜ ℍ) (hH₀ : IsotopicToIdentity H₀) (hH₁ : IsotopicToIdentity H₁)
    (hMap₀ : MapsTo H₀ (cutComponent Γ F z₀) (cutComponent Λ F' w₀))
    (hMap₁ : MapsTo H₁ (cutComponent Γ F z₁) (cutComponent Λ F' w₁))
    (η₀ : pieceGroup Λ F' w₀) (η₁ : pieceGroup Λ F' w₁)
    (a₀ a₁ b₀ b₁ : ℝ) (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0)
    (hAxis₀ : ∀ t : ℝ, H₀ ((P) • Axial.axis t) =
      ((η₀ : SL(2, ℝ)) * (Q)) • Axial.axis (a₀*t+b₀))
    (hAxis₁ : ∀ t : ℝ, H₁ ((P) • Axial.axis t) =
      ((η₁ : SL(2, ℝ)) * (Q)) • Axial.axis (a₁*t+b₁)) :
    0 < a₀*a₁ := by
  have hz₀' := mem_cutComponent Γ F z₀ hz₀
  have hz₁' := mem_cutComponent Γ F z₁ hz₁
  have hPair := actual_opposite_cut_chambers_frame_sign Γ F hs hd c hc δ
    z₀ z₁ hDistinct hFront₀ hFront₁ z₀ hz₀' z₁ hz₁'
  have hP₀ : ((P)⁻¹ • z₀).re ≠ 0 := by intro h; rw [h,zero_mul] at hPair; exact (lt_irrefl 0) hPair
  have hP₁ : ((P)⁻¹ • z₁).re ≠ 0 := by intro h; rw [h,mul_zero] at hPair; exact (lt_irrefl 0) hPair
  let x₀ : ℍ := (η₀⁻¹ : pieceGroup Λ F' w₀) • H₀ z₀
  let x₁ : ℍ := (η₁⁻¹ : pieceGroup Λ F' w₁) • H₁ z₁
  have hx₀ := pieceComponent_invariant Λ F' w₀ (η₀⁻¹) (H₀ z₀) (hMap₀ hz₀')
  have hx₁ := pieceComponent_invariant Λ F' w₁ (η₁⁻¹) (H₁ z₁) (hMap₁ hz₁')
  have hPair' := actual_opposite_cut_chambers_frame_sign Λ F' hs' hd' c' hc' δ'
    w₀ w₁ hDistinct' hFront₀' hFront₁' x₀ hx₀ x₁ hx₁
  have h₀ := original_plane_cuff_affine_slope_controls_side P
    ((η₀ : SL(2, ℝ)) * Q) H₀ hH₀ a₀ b₀ ha₀ hAxis₀ z₀ hP₀
  have h₁ := original_plane_cuff_affine_slope_controls_side P
    ((η₁ : SL(2, ℝ)) * Q) H₁ hH₁ a₁ b₁ ha₁ hAxis₁ z₁ hP₁
  rw [mul_inv_rev,mul_smul] at h₀ h₁
  have h' := mul_pos h₀ h₁
  have hPos := mul_pos_of_neg_of_neg hPair hPair'
  apply (mul_pos_iff_of_pos_right hPos).mp
  exact (show (a₀*a₁) * ((((P)⁻¹ • z₀).re * ((P)⁻¹ • z₁).re) *
      (((Q)⁻¹ • x₀).re * ((Q)⁻¹ • x₁).re)) > 0 by
    change 0 < (a₀*a₁) * ((((P)⁻¹ • z₀).re * ((P)⁻¹ • z₁).re) *
      (((Q)⁻¹ • ((η₀ : SL(2, ℝ))⁻¹ • H₀ z₀)).re * ((Q)⁻¹ • ((η₁ : SL(2, ℝ))⁻¹ • H₁ z₁)).re))
    convert h' using 1; ring)

end WP.V5.Local.MarkedReference
