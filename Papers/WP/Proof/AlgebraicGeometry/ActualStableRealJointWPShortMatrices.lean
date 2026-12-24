import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortFrame

/-! A short pair of punctures determines its orbit by the unit cusp period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit

open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicGaps.Normal OrderTrace
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.BorderedWP WP.V5.GenuineChildCut

local notation "M" => SL(2, ℝ)
variable {Γ : Subgroup SL(2, ℝ)} {a b d : Γ} {P A B : SL(2, ℝ)}



def slide (c x : ℝ) : M :=
  ⟨!![1-c*x, c*x^2; -c, 1+c*x],by simp [Matrix.det_fin_two]; ring⟩

theorem slide_entries (c x : ℝ) : (slide c x) 1 0 = -c ∧ tau (slide c x) = 2 := by
  simp [slide,tau]
  ring

theorem slide_back (c x : ℝ) : (slide c x)⁻¹ = slide (-c) x := by
  apply inv_eq_of_mul_eq_one_right
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slide,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem slide_cross (c d x y : ℝ) :
    tau (slide c x * slide d y) = 2-c*d*(y-x)^2 ∧
      (slide c x * slide d y) 1 0 = c*d*(y-x)-c-d := by
  constructor <;> simp [tau,slide,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem slide_translation (c x t : ℝ) :
    unipotent t * slide c x * unipotent (-t) = slide c (x+t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slide,unipotent,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem slide_times (c x t : ℝ) :
    tau (slide c x * unipotent t) = 2-c*t := by
  simp [slide,tau,unipotent,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem as_slide (h : tau B = 2) (c : ℝ) (hc : c ≠ 0) (hb : B 1 0 = -c) :
    ∃ x, B = slide c x := by
  have he := B.property
  rw [Matrix.det_fin_two,hb] at he
  unfold tau at h
  let x := (1-B 0 0)/c
  have h₀ : B 0 0 = 1-c*x := by unfold x; field_simp; ring
  have h₁ : B 1 1 = 1+c*x := by linarith
  rw [h₀,h₁] at he
  have h₂ : B 0 1 = c*x^2 := mul_left_cancel₀ hc (by nlinarith only [he])
  refine ⟨x,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slide,h₀,h₁,h₂,hb]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit
