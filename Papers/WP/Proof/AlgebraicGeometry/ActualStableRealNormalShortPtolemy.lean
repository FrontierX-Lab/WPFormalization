import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalShortBound

/-! An ordered four-wall configuration satisfies the product estimate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.ConvexDomain
variable {G : Subgroup SL(2, ℝ)} {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)
open WP.Geometry.HyperbolicModel.Axial.Periods


namespace Short

def top (A B : SL(2, ℝ)) := A 1 1 * B 0 1 - A 0 1 * B 1 1
def bot (A B : SL(2, ℝ)) := A 1 0 * B 0 0 - A 0 0 * B 1 0

theorem size_pair (A B : SL(2, ℝ)) : size (A⁻¹ * B) = top A B * bot A B := by
  norm_num [size,top,bot,Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two,
    Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem ptolemy {A B C : SL(2, ℝ)} (ha : aligned A) (hc : aligned C)
    (h : 0 < top A B ∧ 0 < bot A B) (k : 0 < top B C ∧ 0 < bot B C) :
    size A * size (B⁻¹ * C) + size C * size (A⁻¹ * B) ≤ size B * size (A⁻¹ * C) := by
  rw [size_pair,size_pair,size_pair]
  have h₁ := mul_nonneg
    (mul_pos (mul_pos (neg_pos.mpr ha.2.1) k.1) hc.2.2.1).le h.2.le
  have h₂ := mul_nonneg
    (mul_pos (mul_pos (neg_pos.mpr hc.2.1) h.1) ha.2.2.1).le k.2.le
  unfold size top bot at *
  linear_combination h₁ + h₂

theorem direct_order {A B : SL(2, ℝ)} (ha : aligned A) (hb : aligned B)
    (h : ∀ s, direct A s → ∀ t, direct B t → s < t) :
    0 < top A B ∧ 0 < bot A B := by
  obtain ⟨s,hs⟩ := exists_balanced ha
  obtain ⟨t,ht⟩ := exists_balanced hb
  have hs' := hs.direct_ray ha
  have ht' := ht.direct_ray hb
  have h₀ := Real.exp_lt_exp.mpr (h s hs' t ht')
  have aux {M : SL(2, ℝ)} (x : ℝ) :
      direct M x ↔ M 0 0 < M 1 0 * Real.exp x ∧ M 0 1 < M 1 1 * Real.exp x := by
    rw [direct,ldiff,rdiff,sub_neg,sub_neg,lt_div_iff₀ (Real.exp_pos _),neg_mul,neg_lt_neg_iff]
  obtain ⟨u,v⟩ := (aux _).mp hs'
  obtain ⟨w,z⟩ := (aux _).mp ht'
  constructor
  · have hm : A 1 1 * Real.exp t ≤ A 0 1 := by
      by_contra! e
      exact (lt_irrefl t) (h t ((aux _).mpr ⟨u.trans (mul_lt_mul_of_pos_left h₀ ha.2.2.1),e⟩)
        t ht')
    unfold top
    linarith [mul_le_mul_of_nonpos_left hm hb.2.2.2.le,
      mul_lt_mul_of_neg_left z ha.2.2.2]
  have hm : B 1 0 * Real.exp s ≤ B 0 0 := by
    by_contra! e
    exact (lt_irrefl s) (h s hs' s ((aux _).mpr
      ⟨e,z.trans (mul_lt_mul_of_neg_left h₀ hb.2.2.2)⟩))
  unfold bot
  linarith [mul_le_mul_of_nonneg_left hm ha.2.2.1.le,
    mul_lt_mul_of_pos_left u hb.2.2.1]

end Short

end WP.Geometry.HyperbolicGaps.Normal
