import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDistanceInterpolation
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLimitSteps

/-! Changing the edge marks preserves all vertex addresses. Testing one
edge at a time shows that two visits to the same vertex have exactly the
same active coefficients and minimize the intervening height. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

variable {m : ℕ} (hm : 0 < m) (q : PlaneShape m)
local notation "Slot" => Fin (2 * m + 1)
local notation "C" => fun f => originalPlaneLabelledTreeContour hm (q, f)
local notation "H" => planeDyckPrefixHeight (Subtype.val q)

private theorem address_eq (f g : Fin m → Fin 3) (k : ℕ) :
    (((C) f).contour.corner k).val.1 = (((C) g).contour.corner k).val.1 := by
  have h (w : Fin m → Fin 3) := originalPlaneSpatialShapeIndex_get (q, w) (((C) w).wrap k)
  have he : originalPlaneSpatialShapeIndex (q, f) (((C) f).wrap k) =
      originalPlaneSpatialShapeIndex (q, g) (((C) g).wrap k) := by
    apply Fin.ext
    change k % (originalPlaneSpatialContour (originalPlaneSpatialTree (q, f)) 0).length =
      k % (originalPlaneSpatialContour (originalPlaneSpatialTree (q, g)) 0).length
    rw [originalPlaneSpatialContour_duration, originalPlaneSpatialContour_duration]
  have hf := h f
  rw [he, h g] at hf
  exact congrArg PlaneContourVisit.source hf.symm

private theorem test_mark (i : Slot) (r : Fin m) :
    let f (k : Fin m) : Fin 3 := if k = r then 2 else 1
    ((((C) f).contour.label (((C) f).contour.corner i.val)) : ℝ) = coeffs q i r := by
  intro f
  have h := (planeLabelPath_grid hm 1 (q, f) i.val (Nat.le_of_lt_succ i.isLt)).symm.trans
    (planeLabelPath_coeffs hm 1 q f i)
  rw [one_mul, one_mul, Finset.sum_eq_single r] at h
  · norm_num [f] at h
    exact h
  · intro b _ hb
    simp [f, hb]
  · simp

theorem same_corner_coeffs (f : Fin m → Fin 3) (i j : Slot)
    (he : ((C) f).contour.corner i.val = ((C) f).contour.corner j.val)
    (r : Fin m) : coeffs q i r = coeffs q j r := by
  let g (k : Fin m) : Fin 3 := if k = r then 2 else 1
  have h : ((C) g).contour.corner i.val = ((C) g).contour.corner j.val := by
    apply planeSpatialVertex_address_injective
    exact (address_eq hm q g f i.val).trans
      ((congrArg (fun v => v.val.1) he).trans (address_eq hm q f g j.val))
  have hi := test_mark hm q i r
  have hj := test_mark hm q j r
  change ((((C) g).contour.label (((C) g).contour.corner i.val)) : ℝ) = _ at hi
  rw [h] at hi
  exact hi.symm.trans hj

theorem same_corner_height (f : Fin m → Fin 3) (i j : Slot) (hij : i ≤ j)
    (he : ((C) f).contour.corner i.val = ((C) f).contour.corner j.val) :
    H i.val = H j.val ∧ ∀ k, i.val ≤ k → k ≤ j.val → H i.val ≤ H k := by
  obtain ⟨l, hl, hmin⟩ := Finset.exists_min_image (Finset.Icc i j) (fun k => H k.val)
    ⟨i, Finset.mem_Icc.mpr ⟨le_rfl, hij⟩⟩
  obtain ⟨hil, hlj⟩ := Finset.mem_Icc.mp hl
  have hl' := coeffs_cov hm q i j l hil hlj
    (fun k hk hk' => hmin k (Finset.mem_Icc.mpr ⟨hk, hk'⟩))
  have h (a : Slot) := coeffs_cov hm q a a a le_rfl le_rfl (by
    intro k hk hk'
    rw [le_antisymm hk' hk])
  have hc : coeffs q i = coeffs q j := funext (same_corner_coeffs hm q f i j he)
  rw [hc] at hl'
  have hi := h i
  rw [hc] at hi
  have h₁ : H i.val = H l.val := Nat.cast_injective (R := ℝ) (hi.symm.trans hl')
  have h₂ : H i.val = H j.val := Nat.cast_injective (R := ℝ) (hi.symm.trans (h j))
  refine ⟨h₂, fun k hk hk' => h₁.trans_le ?_⟩
  exact hmin ⟨k, hk'.trans_lt j.isLt⟩ (Finset.mem_Icc.mpr ⟨hk, hk'⟩)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
