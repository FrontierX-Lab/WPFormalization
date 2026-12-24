import Papers.WP.Proof.Topology.PlanarFirstExit
import Vendor.PlanarJordan.Schoenflies.GeneralCrosscut
import Vendor.PlanarJordan.Schoenflies.JordanClosed

noncomputable section
open Metric Set Schoenflies

namespace WP.Topology.PlanarHorizontalCrosscut

def horizontalLinear : ℝ →ₗ[ℝ] Plane where
  toFun t := Plane.mk t 0
  map_add' a b := by ext i; fin_cases i <;> simp
  map_smul' a b := by ext i; fin_cases i <;> simp

@[simp] theorem horizontalLinear_apply (t : ℝ) : horizontalLinear t = Plane.mk t 0 := rfl

lemma continuous_horizontal : Continuous (fun t : ℝ => Plane.mk t 0) :=
  horizontalLinear.continuous_of_finiteDimensional

lemma horizontal_segment (l r : ℝ) (hlr : l ≤ r) :
    segment ℝ (Plane.mk l 0) (Plane.mk r 0) = (fun t => Plane.mk t 0) '' Icc l r := by
  rw [← segment_eq_Icc hlr]
  exact (image_segment ℝ horizontalLinear.toAffineMap l r).symm

/-- A bounded open set containing the horizontal unit interval admits two
first-exit endpoints; every point strictly between them remains in the open set. -/
theorem exists_horizontal_endpoints {U : Set Plane} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U)
    (hunit : ∀ t ∈ Icc (-1 : ℝ) 1, Plane.mk t 0 ∈ U) :
    ∃ l r : ℝ, l < -1 ∧ 1 < r ∧
      Plane.mk l 0 ∈ frontier U ∧ Plane.mk r 0 ∈ frontier U ∧
      ∀ t ∈ Ioo l r, Plane.mk t 0 ∈ U := by
  obtain ⟨B,hB,hbound⟩ := hUb.exists_pos_norm_le
  have hfar (ε : ℝ) (hε : |ε| = 1) : Plane.mk (ε * (B + 2)) 0 ∉ U := by
    intro hmem
    have hle := (Plane.abs_zero_le_supNorm (Plane.mk (ε * (B + 2)) 0)).trans
      (Plane.supNorm_le_norm _)
    have hle' := hbound _ hmem
    change |ε * (B + 2)| ≤ _ at hle
    simp only [ abs_mul, hε, one_mul,
      abs_of_pos (by linarith : 0 < B + 2)] at hle
    linarith
  have hright : Plane.mk (B + 2) 0 ∉ U := by simpa using hfar 1 (by norm_num)
  have hleft : Plane.mk (-(B + 2)) 0 ∉ U := by simpa using hfar (-1) (by norm_num)
  obtain ⟨r,hr,hfr,hbefr⟩ := PlanarFirstExit.exists_firstExit hU continuous_horizontal
    (show (1 : ℝ) ≤ B + 2 by linarith) (hunit 1 (by norm_num)) hright
  obtain ⟨s,hs,hfs,hbefs⟩ := PlanarFirstExit.exists_firstExit hU
    (continuous_horizontal.comp continuous_neg)
    (show (1 : ℝ) ≤ B + 2 by linarith) (hunit (-1) (by norm_num)) hleft
  refine ⟨-s,r,by linarith [hs.1],hr.1,hfs,hfr,?_⟩
  intro t ht
  by_cases htr : 1 ≤ t
  · exact hbefr t ⟨htr,ht.2⟩
  by_cases htl : t ≤ -1
  · have hm := hbefs (-t) ⟨by linarith, by linarith [ht.1]⟩
    simpa using hm
  · exact hunit t ⟨by linarith, by linarith⟩

/-- A Jordan region containing the horizontal unit interval has a polygonal
crosscut passing through that interval. This supplies a genuine crosscut to the
vendored general-crosscut theorem, with no assumption of an annulus theorem. -/
theorem exists_horizontal_crosscut {C : Set Plane} (hC : IsJordanCurve C)
    (hunit : ∀ t ∈ Icc (-1 : ℝ) 1, Plane.mk t 0 ∈ inside C) :
    ∃ l r : ℝ, l < -1 ∧ 1 < r ∧
      IsCrosscut C (segment ℝ (Plane.mk l 0) (Plane.mk r 0))
        (Plane.mk l 0) (Plane.mk r 0) := by
  have hsep := jordan_curve_theorem hC
  obtain ⟨l,r,hl,hr,hfl,hfr,hbetween⟩ :=
    exists_horizontal_endpoints hsep.isOpen_inside hsep.isBounded_inside hunit
  have hlr : l < r := by linarith
  have hne : Plane.mk l 0 ≠ Plane.mk r 0 := by
    intro he
    have hcoord := congrArg (fun p : Plane => p 0) he
    exact hlr.ne hcoord
  refine ⟨l,r,hl,hr,hC,isArcBetween_segment hne,isPolygonal_segment _ _,?_,?_,?_⟩
  · rwa [hsep.frontier_inside] at hfl
  · rwa [hsep.frontier_inside] at hfr
  · rintro x ⟨hxseg,hxends⟩
    rw [horizontal_segment l r hlr.le] at hxseg
    obtain ⟨t,ht,rfl⟩ := hxseg
    have htl : t ≠ l := by
      intro he
      subst t
      exact hxends (by simp)
    have htr : t ≠ r := by
      intro he
      subst t
      exact hxends (by simp)
    exact hbetween t ⟨lt_of_le_of_ne ht.1 htl.symm, lt_of_le_of_ne ht.2 htr⟩

end WP.Topology.PlanarHorizontalCrosscut
