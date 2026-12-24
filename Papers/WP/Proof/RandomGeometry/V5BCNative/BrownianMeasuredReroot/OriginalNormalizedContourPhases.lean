import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalFiniteSnakeContourMap
import Mathlib.Algebra.Order.Floor.Ring

/-! Changing roots on the original continuous contour corresponds to
changing the origin of the same circle, including both seam values. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped unitInterval

namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.TangentCoding

/-- Forward contour time from one marked contour position to another,
with a unique representative in the half-open unit interval. -/
def relativeContourTime (s t : I) : I :=
  ⟨Int.fract ((t : ℝ) - s), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

theorem relativeContourTime_lt_one (s t : I) : (relativeContourTime s t : ℝ) < 1 :=
  Int.fract_lt_one _

theorem relativeContourTime_self (s : I) : relativeContourTime s s = 0 := by
  apply Subtype.ext
  change Int.fract ((s : ℝ) - s) = 0
  rw [sub_self, Int.fract_zero]

theorem relativeContourTime_of_le {s t : I} (hst : s ≤ t)
    (h : (t : ℝ) - s < 1) :
    (relativeContourTime s t : ℝ) = (t : ℝ) - s :=
  Int.fract_eq_self.mpr ⟨sub_nonneg.mpr hst, h⟩

theorem relativeContourTime_of_lt {s t : I} (hts : t < s)
    (h : (s : ℝ) - t < 1) :
    (relativeContourTime s t : ℝ) = 1 + (t : ℝ) - s := by
  change Int.fract ((t : ℝ) - s) = _
  have h' : 0 ≤ (t : ℝ) - s + 1 := by linarith only [h]
  have h'' : (t : ℝ) - s + 1 < 1 := by linarith only [show (t : ℝ) < s from hts]
  rw [← Int.fract_add_one, Int.fract_eq_self.mpr ⟨h', h''⟩]
  ring

theorem relativeContourTime_zero {t : I} (ht : (t : ℝ) < 1) :
    relativeContourTime 0 t = t := by
  apply Subtype.ext
  change Int.fract ((t : ℝ) - 0) = (t : ℝ)
  rw [sub_zero, Int.fract_eq_self.mpr ⟨t.property.1, ht⟩]

private theorem fract_contourRotation (s t : I) :
    Int.fract (finiteContourRotate s t : ℝ) = Int.fract ((s : ℝ) + t) := by
  change Int.fract (if (s : ℝ) + t ≤ 1 then (s : ℝ) + t else (s : ℝ) + t - 1) = _
  split
  · rfl
  · exact Int.fract_sub_one _

theorem fract_rotate_relativeContourTime (o s t : I) :
    Int.fract (finiteContourRotate (relativeContourTime o s) (relativeContourTime s t) : ℝ) =
      Int.fract (relativeContourTime o t : ℝ) := by
  rw [fract_contourRotation]
  change Int.fract (Int.fract ((s : ℝ) - o) + Int.fract ((t : ℝ) - s)) =
    Int.fract (Int.fract ((t : ℝ) - o))
  rw [Int.fract_fract_add_fract, Int.fract_fract]
  congr 1
  ring

theorem fract_rotate_zero_relativeContourTime (s t : I) :
    Int.fract (finiteContourRotate s (relativeContourTime s t) : ℝ) = Int.fract (t : ℝ) := by
  rw [fract_contourRotation]
  change Int.fract ((s : ℝ) + Int.fract ((t : ℝ) - s)) = _
  rw [Int.fract_add_fract]
  congr 1
  ring

private theorem relativeContourTime_phase_eq {s t : I}
    (h : Int.fract (s : ℝ) = Int.fract (t : ℝ)) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  by_cases hs : (s : ℝ) = 1 <;> by_cases ht : (t : ℝ) = 1
  · exact Or.inl (Subtype.ext (hs.trans ht.symm))
  · right
    right
    rw [hs, Int.fract_one,
      Int.fract_eq_self.mpr ⟨t.property.1, lt_of_le_of_ne t.property.2 ht⟩] at h
    exact ⟨Subtype.ext hs, Subtype.ext h.symm⟩
  · right
    left
    rw [ht, Int.fract_one,
      Int.fract_eq_self.mpr ⟨s.property.1, lt_of_le_of_ne s.property.2 hs⟩] at h
    exact ⟨Subtype.ext h, Subtype.ext ht⟩
  · left
    rw [Int.fract_eq_self.mpr ⟨s.property.1, lt_of_le_of_ne s.property.2 hs⟩,
      Int.fract_eq_self.mpr ⟨t.property.1, lt_of_le_of_ne t.property.2 ht⟩] at h
    exact Subtype.ext h

private theorem intervalLabelCost_comm (e : C(ℝ, ℝ)) (s t : ℝ) :
    intervalLabelCost e s t = intervalLabelCost e t s := by
  unfold intervalLabelCost
  rw [uIcc_comm, add_comm]

private theorem intervalLabelCost_seam (e : C(ℝ, ℝ)) (he : e ∈ rootedUnitContourLifetimes)
    (t : I) : intervalLabelCost e 0 t = intervalLabelCost e 1 t := by
  have hInf (a : ℝ) (ha : a = 0 ∨ a = 1) : sInf ((e : ℝ → ℝ) '' uIcc a (t : ℝ)) = 0 := by
    have hZero : (0 : ℝ) ∈ (e : ℝ → ℝ) '' uIcc a (t : ℝ) := by
      refine ⟨a, left_mem_uIcc, ?_⟩
      rcases ha with ha | ha
      · rw [ha]; exact he.1
      · rw [ha]; exact he.2.1
    have hA : a ∈ Icc (0 : ℝ) 1 := by
      rcases ha with rfl | rfl <;> norm_num
    exact le_antisymm (csInf_le (isCompact_uIcc.image e.continuous).bddBelow hZero)
      (le_csInf ⟨0, hZero⟩ fun _ hy => by
        rcases hy with ⟨x, hx, rfl⟩
        exact he.2.2 x (uIcc_subset_Icc hA t.property hx))
  change e 0 + e (t : ℝ) - 2 * sInf ((e : ℝ → ℝ) '' uIcc 0 (t : ℝ)) =
    e 1 + e (t : ℝ) - 2 * sInf ((e : ℝ → ℝ) '' uIcc 1 (t : ℝ))
  rw [he.1, he.2.1, hInf 0 (Or.inl rfl), hInf 1 (Or.inr rfl)]

theorem intervalLabelCost_eq_of_equalContourPhases (e : C(ℝ, ℝ))
    (he : e ∈ rootedUnitContourLifetimes) {s s' t t' : I}
    (hs : Int.fract (s : ℝ) = Int.fract (s' : ℝ))
    (ht : Int.fract (t : ℝ) = Int.fract (t' : ℝ)) :
    intervalLabelCost e s t = intervalLabelCost e s' t' := by
  have hLeft (a b c : I) (h : Int.fract (a : ℝ) = Int.fract (b : ℝ)) :
      intervalLabelCost e a c = intervalLabelCost e b c := by
    rcases relativeContourTime_phase_eq h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact intervalLabelCost_seam e he c
    · exact (intervalLabelCost_seam e he c).symm
  rw [hLeft s s' t hs, intervalLabelCost_comm e (s' : ℝ) (t : ℝ),
    hLeft t t' s' ht, intervalLabelCost_comm e (t' : ℝ) (s' : ℝ)]

theorem intervalLabelCost_recode_relativeContourTime (e : C(ℝ, ℝ))
    (he : e ∈ rootedUnitContourLifetimes) (o r s t : I) :
    intervalLabelCost (recodeUnitContourLifetime (relativeContourTime o r) e)
        (relativeContourTime r s) (relativeContourTime r t) =
      intervalLabelCost e (relativeContourTime o s) (relativeContourTime o t) := by
  let a := relativeContourTime o r
  let b := relativeContourTime r s
  let c := relativeContourTime r t
  trans intervalLabelCost e (finiteContourRotate a b) (finiteContourRotate a c)
  · have h := intervalLabelCost_reroot_unit e e.continuous he.1 he.2.1 he.2.2 a b c
      (finiteContourRotate a b) (finiteContourRotate a c) rfl rfl
    change intervalLabelCost (rerootedUnitContourLifetime a e) b c = _ at h
    change intervalLabelCost (recodeUnitContourLifetime a e) b c = _
    unfold intervalLabelCost at h ⊢
    have hImage :
        (recodeUnitContourLifetime a e : ℝ → ℝ) '' uIcc (b : ℝ) c =
          rerootedUnitContourLifetime a e '' uIcc (b : ℝ) c := by
      apply image_congr
      intro x hx
      exact recodeUnitContourLifetime_apply_mem a
        ⟨x, uIcc_subset_Icc b.property c.property hx⟩ e he
    change (recodeUnitContourLifetime a e) (b : ℝ) +
        (recodeUnitContourLifetime a e) (c : ℝ) -
        2 * sInf ((recodeUnitContourLifetime a e : ℝ → ℝ) '' uIcc (b : ℝ) c) = _
    rw [hImage, recodeUnitContourLifetime_apply_mem a b e he,
      recodeUnitContourLifetime_apply_mem a c e he]
    exact h
  · exact intervalLabelCost_eq_of_equalContourPhases e he
      (fract_rotate_relativeContourTime o r s) (fract_rotate_relativeContourTime o r t)

end WP.V5.Brownian.MeasuredReroot
