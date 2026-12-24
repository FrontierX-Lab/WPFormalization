import Papers.WP.Proof.Geometry.ActualConvexDomainCanonicalArea
import Papers.WP.Proof.Local.CosetUnfolding.Integral
import Mathlib.GroupTheory.Index

/-! Actual physical area under an intrinsic subgroup cover of the same
closed invariant chamber, including an unbounded number of sheets. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open WP.V5.Local.CosetUnfolding

variable (G H : Subgroup SL(2, ℝ))
  [DiscreteTopology G] [DiscreteTopology H] [IsCancelSMul G ℍ] [IsCancelSMul H ℍ]
variable (hHG : H ≤ G) (C : Set ℍ) (hI : Invariant G C) (hC : IsClosed C)

private def intrinsicSubgroupEquiv : H.comap G.subtype ≃* H where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨⟨x.val,hHG x.property⟩,x.property⟩
  left_inv _x := Subtype.ext (Subtype.ext rfl)
  right_inv _x := Subtype.ext rfl
  map_mul' _x _y := Subtype.ext rfl

include hHG hI hC in
/-- Every sheet contributes precisely the original physical area of the
same invariant chamber, even when the subgroup has infinite index. -/
theorem actual_invariant_chamber_subgroup_area :
    OrbitSurface.area H (imageDomain H C) =
      ∑' _ : G ⧸ H.comap G.subtype, OrbitSurface.area G (imageDomain G C) := by
  let K := H.comap G.subtype
  let e := intrinsicSubgroupEquiv G H hHG
  have hIH : Invariant H C := fun γ x hx => hI ⟨γ,hHG γ.property⟩ x hx
  have hSemiconj (g : H) : Function.Semiconj (id : ℍ → ℍ) ((e.symm g) • ·) (g • ·) :=
    fun _ => rfl
  have hFund : IsFundamentalDomain K (OrbitSurface.fundamentalDomain H) (volume : Measure ℍ) := by
    simpa only [preimage_id] using (OrbitSurface.isFundamentalDomain H).preimage_of_equiv
      (MeasurePreserving.id volume).quasiMeasurePreserving e.symm.bijective hSemiconj
  let f := C.indicator (fun _ : ℍ => (1 : ℝ≥0∞))
  have hInv (a : G) (x : ℍ) : f (a • x) = f x := by
    by_cases hx : x ∈ C
    · rw [show f (a • x) = 1 from indicator_of_mem (hI a x hx) _,
        show f x = 1 from indicator_of_mem hx _]
    · have hy : a • x ∉ C := fun hy => hx (by simpa only [inv_smul_smul] using hI a⁻¹ _ hy)
      rw [show f (a • x) = 0 from indicator_of_notMem hy _,
        show f x = 0 from indicator_of_notMem hx _]
  have h := lintegral_coset_unfolding K (OrbitSurface.isFundamentalDomain G) hFund f
    (fun a x => hInv a.val x)
  have hStep (J : Subgroup SL(2, ℝ)) [DiscreteTopology J] [IsCancelSMul J ℍ]
      (hJ : Invariant J C) :
      (∫⁻ x in OrbitSurface.fundamentalDomain J, f x) = OrbitSurface.area J (imageDomain J C) := by
    change (∫⁻ x in OrbitSurface.fundamentalDomain J, C.indicator (fun _ : ℍ => (1 : ℝ≥0∞)) x) = _
    rw [lintegral_indicator hC.measurableSet,lintegral_const,one_mul,
      Measure.restrict_apply_univ,Measure.restrict_apply hC.measurableSet,
      OrbitSurface.area_apply J (imageDomain_closed J C hJ hC).measurableSet,
      preimage_imageDomain J C hJ]
  rw [← hStep H hIH,h,← hStep G hI]
  apply tsum_congr
  intro q
  simp only [hInv]

include hHG hI hC in
/-- Equality, or the same upper bound, forces an intrinsic cover of a
positive finite chamber to have one sheet. -/
theorem actual_invariant_chamber_eq_of_subgroup_area_le
    (hPositive : OrbitSurface.area G (imageDomain G C) ≠ 0)
    (hFinite : OrbitSurface.area G (imageDomain G C) ≠ ⊤)
    (hLe : OrbitSurface.area H (imageDomain H C) ≤ OrbitSurface.area G (imageDomain G C)) :
    H = G := by
  let K := H.comap G.subtype
  let a := OrbitSurface.area G (imageDomain G C)
  have h := actual_invariant_chamber_subgroup_area G H hHG C hI hC
  have hFin : Finite (G ⧸ K) := by
    by_contra hb
    let : Infinite (G ⧸ K) := not_finite_iff_infinite.mp hb
    rw [h,ENNReal.tsum_const_eq_top_of_ne_zero hPositive] at hLe
    exact hFinite (top_unique hLe)
  let : Fintype (G ⧸ K) := Fintype.ofFinite _
  have hA : (↑K.index : ℝ≥0∞) * a ≤ a := by
    change OrbitSurface.area H (imageDomain H C) = ∑' _ : G ⧸ K, a at h
    rw [tsum_fintype,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
      ← Nat.card_eq_fintype_card,← Subgroup.index_eq_card] at h
    exact h.symm ▸ hLe
  have hReal := ENNReal.toReal_mono hFinite hA
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast] at hReal
  have hOne : K = ⊤ := by
    by_contra hNe
    have hIdx : 1 < K.index := Subgroup.one_lt_index_of_ne_top hNe
    have hi : (1 : ℝ) < K.index := by exact_mod_cast hIdx
    have ha : 0 < a.toReal := ENNReal.toReal_pos hPositive hFinite
    nlinarith only [hReal,ha,mul_pos (sub_pos.mpr hi) ha]
  refine le_antisymm hHG ?_
  intro g hg
  change (⟨g,hg⟩ : G) ∈ K
  rw [hOne]
  exact Subgroup.mem_top _

end WP.Geometry.HyperbolicModel.ConvexDomain
