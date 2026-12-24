import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFaceMoves
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanIntrinsicCoordinates

/-! A common normalized probe for a pair of moving axial words. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Topology
open scoped MatrixGroups Pointwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCollar (diagonal_val)

local notation "q" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)
local notation "D" => WP.Geometry.HyperbolicModel.Axial.diagonal

open Holonomy Holonomy.Goldman Holonomy.Goldman.Periods
open WP.V5.Local.Joint WP.V5.Local.Statements WP.V5.BoundaryRelabelProposal
open WP.V5.Local.CutTree
open scoped UpperHalfPlane

local notation "up" => ((0,1,0,1) : Slot)

def UnitProbe (A B C : PSL2) : Prop :=
  ∃ (l : ℝ) (M : SL(2, ℝ)), 0 < l ∧ |M 0 1| = 1 ∧
    A = C * q (D l) * C⁻¹ ∧ B = C * q M * C⁻¹

theorem UnitProbe.unique {A B U V : PSL2} (h : UnitProbe A B U) (k : UnitProbe A B V) :
    U = V := by
  obtain ⟨l,M,hl,hm,hu,hu'⟩ := h
  obtain ⟨s,N,hs,hn,hv,hv'⟩ := k
  obtain ⟨P,hP⟩ := QuotientGroup.mk_surjective (U⁻¹ * V)
  change q P = U⁻¹ * V at hP
  have he (m n : SL(2, ℝ)) (eq : U * q m * U⁻¹ = V * q n * V⁻¹) :
      q m = q (P * n * P⁻¹) := by
    rw [map_mul,map_mul,map_inv,hP]
    calc
      _ = U⁻¹ * (U * q m * U⁻¹) * U := by group
      _ = _ := by rw [eq]; group
  have h₁ : q P = 1 := normalized_axial_pair_projective_conjugator_eq_one l s hl hs P M N
    (he _ _ (hu.symm.trans hv)) (he _ _ (hu'.symm.trans hv')) hm hn
  exact inv_mul_eq_one.mp (hP.symm.trans h₁)

variable {X : Type*} [TopologicalSpace X] {A B C : X → PSL2}

theorem continuous_probe (ha : Continuous A) (hb : Continuous B)
    (hx : ∀ x, IsAxial (B x)) (h : ∀ x, UnitProbe (A x) (B x) (C x)) :
    Continuous C := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨l,M,hl,hm,hu,hv⟩ := h x
  obtain ⟨P,hP⟩ := QuotientGroup.mk_surjective (C x)
  change q P = C x at hP
  obtain ⟨W,hW,hW₀,hwe⟩ := actual_axial_frame_continuous_locally_through
    ha.continuousAt P l hl (by rw [hu,← hP]; rfl)
  obtain ⟨v,hv',_,he⟩ := exists_continuousAt_axial_SL_lift (B x) (hx x)
  let V (z : X) := v (B z)
  have hV : ContinuousAt V x := hv'.comp' hb.continuousAt
  have hv'' : ∀ᶠ z in 𝓝 x, q (V z) = B z := hb.continuousAt.tendsto.eventually he
  have hf : q ((W x)⁻¹ * V x * W x) = q M := by
    rw [map_mul,map_mul,map_inv,hW₀,hP,hv''.self_of_nhds,hv]
    group
  have ht : |((W x)⁻¹ * V x * W x) 0 1| = 1 := by
    rcases sl_mk_eq_sign _ _ hf with ha|ha
    · rw [ha,hm]
    rw [ha]
    simpa only [Matrix.SpecialLinearGroup.coe_neg,Matrix.neg_apply,abs_neg] using hm
  obtain ⟨F,hF,hf'⟩ := normalize_actual_fricke_pair_locally x A B W V hW hV hwe hv''
    (abs_ne_zero.mp (ht.trans_ne one_ne_zero))
  apply (show ContinuousAt (fun z => q (F z)) x from
    QuotientGroup.continuous_mk.continuousAt.comp' hF).congr
  exact hf'.mono fun z hz => UnitProbe.unique hz (h z)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face
