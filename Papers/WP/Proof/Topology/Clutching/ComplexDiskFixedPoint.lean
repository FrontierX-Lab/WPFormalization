import Papers.WP.Proof.Topology.Clutching.CircleWindingNormalization

/-! The fixed-point theorem for the complex disk from the actual boundary winding. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped unitInterval

namespace WP.CircleLift

/-- Every continuous endomorphism of the complex closed unit disk fixes a
point. The nonvanishing displacement would give a boundary loop of winding
both zero and one. -/
theorem exists_complex_disk_fixedPoint (f : C(ClosedDisk, ClosedDisk)) :
    ∃ x, f x = x := by
  by_contra! hFixed
  let D : C(ClosedDisk, ℂ) :=
    ⟨fun x => (x : ℂ) - (f x : ℂ), continuous_subtype_val.sub
      (continuous_subtype_val.comp f.continuous)⟩
  have hD (x : ClosedDisk) : D x ≠ 0 := by
    intro h
    exact hFixed x (Subtype.ext (sub_eq_zero.mp h).symm)
  let B := boundaryMap (phaseMap D hD)
  let W : C(I × Circle, ℂ) :=
    ⟨fun a => (a.2 : ℂ) - (a.1 : ℝ) • (f (boundaryPoint a.2) : ℂ),
      (continuous_subtype_val.comp continuous_snd).sub
      ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp
        (f.continuous.comp (boundaryPoint_continuous.comp continuous_snd))))⟩
  have hW (a : I × Circle) : W a ≠ 0 := by
    intro h
    have he : (a.2 : ℂ) = (a.1 : ℝ) • (f (boundaryPoint a.2) : ℂ) := sub_eq_zero.mp h
    rcases a.1.2.2.eq_or_lt with hOne | hlt
    · rw [hOne, one_smul] at he
      exact hFixed _ (Subtype.ext he.symm)
    · have hn := congrArg norm he
      rw [Circle.norm_coe, norm_smul, Real.norm_eq_abs, abs_of_nonneg a.1.2.1] at hn
      have hBound := mul_le_of_le_one_right a.1.2.1 (f (boundaryPoint a.2)).2
      linarith
  let H := phaseMap W hW
  have hZero (z : Circle) : H (0, z) = z := by
    have hz : W (0, z) = (z : ℂ) := by
      change (z : ℂ) - (0 : ℝ) • (f (boundaryPoint z) : ℂ) = _
      simp
    change phase (W (0, z)) (hW _) = z
    apply Circle.ext
    simp [phase_coe, hz]
  have hOne (z : Circle) : H (1, z) = B z := by
    have hz : W (1, z) = D (boundaryPoint z) := by
      change (z : ℂ) - (1 : ℝ) • (f (boundaryPoint z) : ℂ) = _
      simp [D, boundaryPoint]
    change phase (W (1, z)) (hW _) = phase (D (boundaryPoint z)) (hD _)
    congr
  have hHom : (normalizedLoop (ContinuousMap.id Circle)).Homotopy (normalizedLoop B) := by
    refine {
      toFun := fun a => H (a.1, turnLoop 1 a.2) / H (a.1, 1)
      continuous_toFun := (H.continuous.comp
        (continuous_fst.prodMk ((turnLoop 1).continuous.comp continuous_snd))).div'
          (H.continuous.comp (continuous_fst.prodMk continuous_const))
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }
    · intro t
      change H (0, turnLoop 1 t) / H (0, 1) = turnLoop 1 t / 1
      rw [hZero, hZero]
    · intro t
      change H (1, turnLoop 1 t) / H (1, 1) = B (turnLoop 1 t) / B 1
      rw [hOne, hOne]
    · intro s t ht
      rcases ht with ht | ht
      · subst t
        change H (s, turnLoop 1 0) / H (s, 1) = (normalizedLoop (ContinuousMap.id Circle)) 0
        rw [(turnLoop 1).source, (normalizedLoop (ContinuousMap.id Circle)).source]
        exact div_self' _
      · have h : t = 1 := ht
        subst t
        change H (s, turnLoop 1 1) / H (s, 1) = (normalizedLoop (ContinuousMap.id Circle)) 1
        rw [(turnLoop 1).target, (normalizedLoop (ContinuousMap.id Circle)).target]
        exact div_self' _
  have hWinding := winding_homotopic ⟨hHom⟩
  rw [winding_normalizedLoop_id, boundary_winding_zero] at hWinding
  norm_num at hWinding

end WP.CircleLift
