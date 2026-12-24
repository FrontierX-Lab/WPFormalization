import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNFrame

/-! Darboux coordinates and the true Jacobian from individual signed cuff contractions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)
open Matrix
variable {d : ℕ}
local notation "I" => Fin d ⊕ Fin d

theorem frame_det (e f : I ≃ Fin (2 * d)) (K : RealModel d →L[ℝ] RealModel d) :
    |(LinearMap.toMatrix (frame e) (frame f) K.toLinearMap).det| = |K.det| := by
  have h : (frame f).det (K.toLinearMap ∘ frame e) =
      (LinearMap.toMatrix (frame e) (frame f) K.toLinearMap).det := by
    rw [Module.Basis.det_apply]
    congr 1
    ext i j
    rw [Module.Basis.toMatrix_apply,LinearMap.toMatrix_apply]
    rfl
  rw [← h,Module.Basis.det_comp,abs_mul,det_frame,mul_one]

theorem frame_pullback (e f : I ≃ Fin (2 * d)) (α : Alt d 2)
    (K : RealModel d →L[ℝ] RealModel d) :
    let J := LinearMap.toMatrix (frame e) (frame f) K.toLinearMap
    gram (frame e) (α.compContinuousLinearMap K) = Jᵀ * gram (frame f) α * J := by
  have h : bilinear (α.compContinuousLinearMap K) =
      (bilinear α).comp K.toLinearMap K.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change α (K ∘ ![x,y]) = α ![K x,K y]
    congr 1
    funext i
    fin_cases i <;> rfl
  unfold gram
  rw [h]
  exact LinearMap.BilinForm.toMatrix_comp _ _ _ _ _

theorem signed_darboux (e : I ≃ Fin (2 * d)) (β : Alt d 2)
    (s : Fin d → ℝ) (hs : ∀ i, s i * s i = 1)
    (hc : ∀ i j, β ![frame e (.inl i), frame e (.inr j)] = Matrix.diagonal s i j)
    (ht : ∀ i j, β ![frame e (.inr i), frame e (.inr j)] = 0) :
    ∃ K : RealModel d →L[ℝ] RealModel d, |K.det| = 1 ∧
      β = (standard d).compContinuousLinearMap K := by
  let A : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i j => β ![frame e (.inl i), frame e (.inl j)]
  have hA : Aᵀ = -A := by ext i j; exact swap_pair _ _ _
  have h : gram (frame e) β = signedBlock A s := by
    ext i j
    rw [gram_apply]
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · exact hc i j
    · rw [swap_pair, hc]
      change -Matrix.diagonal s j i = -Matrix.diagonal s i j
      by_cases hij : i = j
      · subst i
        rfl
      simp [hij,Ne.symm hij]
    · exact ht i j
  let f := interleave d
  let K := ((LinearMap.toMatrix (frame e) (frame f)).symm (shear A s)).toContinuousLinearMap
  have hK : LinearMap.toMatrix (frame e) (frame f) K.toLinearMap = shear A s :=
    LinearEquiv.apply_symm_apply _ _
  refine ⟨K,?_,gram_injective (frame e) ?_⟩
  · rw [← frame_det e f,hK,shear_det A hA s hs]
  rw [h,frame_pullback e f, hK,gram_standard, shear_product A hA s]

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
