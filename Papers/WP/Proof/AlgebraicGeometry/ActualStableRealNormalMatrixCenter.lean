import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalBendReverse

/-! The projective centralizer of a normalized boundary and a non-stabilizing word is trivial. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Local WP.V5.Local.CoreCover WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Stage1.FGCore WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicThin WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.CoreEndsDictionary WP.V5.Spectral.QuotientConjugacyProof


namespace OrderTrace


open WP.Geometry.HyperbolicCollar
open Real



theorem commute_diagonal {D : SL(2, ℝ)} {x : ℝ} (hx : x ≠ 0)
    (h : D * diagonal x = diagonal x * D) : D 0 1 = 0 ∧ D 1 0 = 0 := by
  have h₁ := congrArg (fun A : SL(2, ℝ) => A 0 1) h
  have h₂ := congrArg (fun A : SL(2, ℝ) => A 1 0) h
  simp [diagonal_val,Matrix.mul_apply,Fin.sum_univ_two] at h₁ h₂
  have hn : exp (x / 2) ≠ (exp (x / 2))⁻¹ := by
    rw [← exp_neg,Ne,exp_eq_exp]
    intro h'
    exact hx (by linarith)
  constructor
  · by_contra he
    exact hn ((mul_left_cancel₀ he (h₁.trans (mul_comm _ _))).symm)
  by_contra he
  exact hn (mul_left_cancel₀ he (h₂.trans (mul_comm _ _)))

theorem scalar_center {D B : SL(2, ℝ)} {x : ℝ} (hx : x ≠ 0) (hb : aligned B)
    (h : D * diagonal x = diagonal x * D) (k : D * B = B * D) : same D 1 := by
  obtain ⟨h₁,h₂⟩ := commute_diagonal hx h
  have h₃ := congrArg (fun A : SL(2, ℝ) => A 0 1) k
  simp [Matrix.mul_apply,Fin.sum_univ_two,h₁] at h₃
  have hh := mul_right_cancel₀ hb.2.1.ne (h₃.trans (mul_comm _ _))
  have he := D.property
  rw [Matrix.det_fin_two,h₁,zero_mul,sub_zero,hh,← sq] at he
  rcases sq_eq_one_iff.mp he with hv|hv
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hh,h₁,h₂,hv]
  right
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hh,h₁,h₂,hv]

theorem centralizes_same {D A B : SL(2, ℝ)} (h : same A B) (k : D * A = A * D) :
    D * B = B * D := by
  rcases h with rfl|rfl
  · exact k
  simpa only [mul_neg,neg_mul,neg_inj] using k

local notation "q" => QuotientGroup.mk' (Subgroup.center (SL(2, ℝ)))

theorem lift_commute {D A : SL(2, ℝ)} (ha : tau A ≠ 0)
    (he : q D * q A = q A * q D) : D * A = A * D := by
  have hh : q (D * A * D⁻¹) = q A := by rw [map_mul,map_mul,map_inv,he,mul_inv_cancel_right]
  rcases BorderedWP.TraceCoordinates.sl_mk_eq_sign _ _ hh with h|h
  · exact mul_inv_eq_iff_eq_mul.mp h
  have ht : tau (D * A * D⁻¹) = tau A := by rw [tau_swap,inv_mul_cancel_left]
  rw [h,tau_neg] at ht
  exact (ha (by linarith)).elim

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
