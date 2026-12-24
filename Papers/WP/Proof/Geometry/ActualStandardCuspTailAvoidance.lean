import Papers.WP.Proof.Geometry.ActualStandardCuspTails
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveAxis
import Papers.WP.Proof.Geometry.HyperbolicAxisClassification

/-! The physical (2 * log Y) length barrier for a closed geodesic
entering a width-one cusp at height (Y). -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0

open Set
open scoped UpperHalfPlane MatrixGroups
open WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicMargulis

namespace WP.Geometry.HyperbolicCusps

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (P : SL(2, ℝ)) (γ : Γ)
  (hForm : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)

include hForm

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem notMem_parabolic_zpowers_of_hyperbolic (d : Γ)
    (hd : 2 < |Matrix.trace (d : SL(2, ℝ)).val|) : d ∉ Subgroup.zpowers γ := by
  rintro ⟨n, rfl⟩
  have ht := signed_inFrame_zpow_in_cusp_frame P (γ : SL(2, ℝ)) 1 one_ne_zero hForm n
  have he : Matrix.trace (inFrame P ((γ : SL(2, ℝ)) ^ n)).val =
      Matrix.trace (((γ : SL(2, ℝ)) ^ n)).val := by
    simpa only [inFrame, inv_inv] using trace_conjugate ((γ : SL(2, ℝ)) ^ n) P⁻¹
  rw [Subgroup.coe_zpow, ← he] at hd
  rcases ht with h | h <;> rw [h] at hd <;>
    norm_num [unipotent, Matrix.trace_fin_two] at hd

/-- A closed geodesic entering the actual height-`Y` tail has period
strictly greater than twice the logarithmic height. The displacement
estimate uses a conjugate of the same deck element at the actual lift. -/
theorem actual_primitive_period_gt_of_meets_standardCuspTail
    (hγ : γ ∈ primitiveParabolics Γ) (Y : ℝ) (hY : 0 < Y)
    (a : PrimitiveAxis (DeckGroup Γ) univ)
    (hMeet : (OrbitSurface.projection Γ '' range a.axis ∩ actualStandardCuspTail Γ P Y).Nonempty) :
    2 * Real.log Y < a.period := by
  rcases hMeet with ⟨p, ⟨_, ⟨t, rfl⟩, ha⟩, ⟨_, ⟨z, hz, rfl⟩, hb⟩⟩
  obtain ⟨b, hb'⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp (ha.trans hb.symm)
  let d := (deckEquiv Γ).symm a.deck
  have hd v : (d : SL(2, ℝ)) • a.axis v = a.axis (v + a.period) := by
    rw [← deckEquiv_apply Γ d, show deckEquiv Γ d = a.deck from (deckEquiv Γ).apply_symm_apply _]
    exact a.translates v
  let e := b * d * b⁻¹
  let f (v : ℝ) := (b : SL(2, ℝ)) • a.axis v
  have hf : Isometry f := (isometry_smul ℍ (b : SL(2, ℝ))).comp a.isometry
  have hShift v : (e : SL(2, ℝ)) • f v = f (v + a.period) := by
    dsimp only [e,f, Subgroup.coe_mul, Subgroup.coe_inv]
    rw [mul_smul, mul_smul, inv_smul_smul, hd]
  have he := hyperbolic_of_positive_axis (e : SL(2, ℝ)) f hf a.period a.period_pos hShift
  have hNot := notMem_parabolic_zpowers_of_hyperbolic Γ P γ hForm e he
  have hLength := actual_unit_cusp_noncusp_displacement Γ P γ e hγ hForm hNot z
  change f t = P • z at hb'
  rw [← hb', hShift, hf.dist_eq, Real.dist_eq] at hLength
  have hBound : 2 * Real.log z.im ≤ a.period := by
    convert hLength using 1
    rw [show t - (t + a.period) = -a.period by ring, abs_neg, abs_of_pos a.period_pos]
  have hLog := Real.log_lt_log hY hz.2
  linarith

/-- In particular a waist of length at most `2 * log 4` cannot intersect
the open original quarter-area tail. -/
theorem actual_short_primitive_disjoint_standardCuspTail
    (hγ : γ ∈ primitiveParabolics Γ) (Y : ℝ) (hY : 0 < Y)
    (a : PrimitiveAxis (DeckGroup Γ) univ) (hs : a.period ≤ 2 * Real.log Y) :
    Disjoint (OrbitSurface.projection Γ '' range a.axis) (actualStandardCuspTail Γ P Y) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hn
  have hgt := actual_primitive_period_gt_of_meets_standardCuspTail Γ P γ hForm hγ Y hY a
    (Set.nonempty_iff_ne_empty.mpr hn)
  exact hs.not_gt hgt

end WP.Geometry.HyperbolicCusps
