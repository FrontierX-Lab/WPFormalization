import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasDeRham
import Papers.WP.Proof.Analysis.Cohomology.ActualRealWedgeChartPullback
import Papers.WP.Proof.Analysis.Cohomology.ActualRealWedgeDifferential

/-! The actual shuffle wedge preserves open-chart compatibility and the
exterior differential satisfies the graded product rule. -/

noncomputable section
set_option autoImplicit false

open Filter
open scoped Topology

namespace WP.Geometry.Cohomology.OpenSmoothChartArrows

variable {ι A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (C : OpenSmoothChartArrows ι A E)

/-- The wedge on all chart arrows is the genuine chartwise shuffle wedge. -/
def wedge {p q : ℕ} (α : C.forms p) (β : C.forms q) : C.forms (p + q) :=
  ⟨fun i x => actualRealContinuousWedge p q (α.val i x) (β.val i x), by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      let W : ModelForm E p →L[ℝ] ModelForm E q →L[ℝ] ModelForm E (p + q) :=
        actualRealContinuousWedge p q
      exact (W.contDiff.fun_comp_contDiffOn (α.property.1 i)).clm_apply (β.property.1 i)
    · intro i x hx
      dsimp only
      rw [β.property.2.1 i x hx, map_zero]
    · intro a x hx
      dsimp only
      rw [C.compatible α a hx, C.compatible β a hx]
      exact actualRealContinuousWedge_compContinuousLinearMap
        (fderiv ℝ (C.arrow a) x) (α.val (C.target a) (C.arrow a x))
        (β.val (C.target a) (C.arrow a x))⟩

theorem wedge_apply {p q : ℕ} (α : C.forms p) (β : C.forms q) (i : ι) (x : E) :
    (C.wedge α β).val i x = actualRealContinuousWedge p q (α.val i x) (β.val i x) := rfl

@[simp] theorem wedge_zero {p q : ℕ} (α : C.forms p) : C.wedge α (0 : C.forms q) = 0 := by
  apply Subtype.ext
  funext i x
  exact map_zero (actualRealContinuousWedge p q (α.val i x))

@[simp] theorem zero_wedge {p q : ℕ} (β : C.forms q) : C.wedge (0 : C.forms p) β = 0 := by
  apply Subtype.ext
  funext i x
  change actualRealContinuousWedge p q 0 (β.val i x) = 0
  simp only [map_zero, _root_.zero_apply]

theorem wedge_sub_left {p q : ℕ} (α α' : C.forms p) (β : C.forms q) :
    C.wedge (α - α') β = C.wedge α β - C.wedge α' β := by
  apply Subtype.ext
  funext i x
  change actualRealContinuousWedge p q (α.val i x - α'.val i x) (β.val i x) =
    actualRealContinuousWedge p q (α.val i x) (β.val i x) -
      actualRealContinuousWedge p q (α'.val i x) (β.val i x)
  rw [map_sub, _root_.sub_apply]

theorem wedge_sub_right {p q : ℕ} (α : C.forms p) (β β' : C.forms q) :
    C.wedge α (β - β') = C.wedge α β - C.wedge α β' := by
  apply Subtype.ext
  funext i x
  exact map_sub (actualRealContinuousWedge p q (α.val i x)) (β.val i x) (β'.val i x)

private theorem cast_apply {p q : ℕ} (h : p = q) (α : C.forms p) (i : ι) (x : E) :
    (h ▸ α : C.forms q).val i x = (h ▸ α.val i x : ModelForm E q) := by
  subst q
  rfl

private theorem cast_zero {p q : ℕ} (h : p = q) : (h ▸ (0 : C.forms p)) = 0 := by
  subst q
  rfl

/-- The compatible shuffle wedge is associative with the indicated degree transport. -/
theorem wedge_assoc {d p q r : ℕ} (C : OpenSmoothChartArrows ι A (Fin d → ℝ))
    (α : C.forms p) (β : C.forms q) (γ : C.forms r) :
    (Nat.add_assoc p q r ▸ C.wedge (C.wedge α β) γ : C.forms (p + (q + r))) =
      C.wedge α (C.wedge β γ) := by
  apply Subtype.ext
  funext i x
  rw [C.cast_apply]
  exact actualRealContinuousWedge_assoc (α.val i x) (β.val i x) (γ.val i x)

/-- The compatible shuffle wedge carries the usual graded commutation sign. -/
theorem wedge_comm {d p q : ℕ} (C : OpenSmoothChartArrows ι A (Fin d → ℝ))
    (α : C.forms p) (β : C.forms q) :
    (Nat.add_comm p q ▸ C.wedge α β : C.forms (q + p)) =
      ((-1 : ℤˣ) ^ (q * p)) • C.wedge β α := by
  apply Subtype.ext
  funext i x
  rw [C.cast_apply]
  exact actualRealContinuousWedge_comm (α.val i x) (β.val i x)

/-- The real constant function `1`, represented on the actual chart domains. -/
def wedgeUnit : C.forms 0 :=
  ⟨fun i => (C.chart i).indicator (fun _ => actualRealContinuousFormOne E), by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact contDiffOn_const.congr fun _ hx => Set.indicator_of_mem hx _
    · intro i x hx
      exact Set.indicator_of_notMem hx _
    · intro a x hx
      dsimp only
      rw [Set.indicator_of_mem (C.overlapSub a hx), Set.indicator_of_mem (C.mapsTo a hx)]
      apply ContinuousAlternatingMap.ext
      intro v
      rfl⟩

theorem wedgeUnit_apply (i : ι) {x : E} (hx : x ∈ C.chart i) :
    C.wedgeUnit.val i x = actualRealContinuousFormOne E := by
  change (C.chart i).indicator (fun _ => actualRealContinuousFormOne E) x = _
  exact Set.indicator_of_mem hx _

/-- The chartwise unit is closed in the actual cochain complex. -/
theorem differential_wedgeUnit : C.differential 0 C.wedgeUnit = 0 := by
  apply Subtype.ext
  funext i x
  by_cases hx : x ∈ C.chart i
  · change (C.differential 0 C.wedgeUnit).val i x = 0
    rw [C.differential_apply C.wedgeUnit i hx]
    have hEq : C.wedgeUnit.val i =ᶠ[𝓝 x] fun _ => actualRealContinuousFormOne E := by
      filter_upwards [(C.chartOpen i).mem_nhds hx] with y hy
      exact C.wedgeUnit_apply i hy
    rw [hEq.extDeriv_eq]
    apply ContinuousAlternatingMap.ext
    intro v
    simp [actualRealContinuousFormOne, extDeriv_constOfIsEmpty,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  · exact (C.differential 0 C.wedgeUnit).property.2.1 i x hx

/-- The unit law is preserved by passage to the actual open chart domains. -/
theorem wedgeUnit_right {d n : ℕ} (C : OpenSmoothChartArrows ι A (Fin d → ℝ)) (α : C.forms n) :
    C.wedge α C.wedgeUnit = α := by
  apply Subtype.ext
  funext i x
  by_cases hx : x ∈ C.chart i
  · rw [C.wedge_apply, C.wedgeUnit_apply i hx]
    exact actualRealContinuousWedge_one_right (α.val i x)
  · rw [(C.wedge α C.wedgeUnit).property.2.1 i x hx, α.property.2.1 i x hx]

/-- Graded Leibniz in the actual compatible complex, including the original
Fréchet pullback and the real alternating shuffle on each overlap. -/
theorem differential_wedge {d p q : ℕ} (C : OpenSmoothChartArrows ι A (Fin d → ℝ))
    (α : C.forms p) (β : C.forms q) :
    C.differential (p + q) (C.wedge α β) =
      (Nat.add_right_comm p 1 q ▸ C.wedge (C.differential p α) β) +
        ((-1 : ℤˣ) ^ p) • C.wedge α (C.differential q β) := by
  apply Subtype.ext
  funext i x
  change (C.differential (p + q) (C.wedge α β)).val i x =
    (Nat.add_right_comm p 1 q ▸ C.wedge (C.differential p α) β : C.forms (p + q + 1)).val i x +
      ((-1 : ℤˣ) ^ p) • (C.wedge α (C.differential q β)).val i x
  rw [C.cast_apply (Nat.add_right_comm p 1 q)]
  by_cases hx : x ∈ C.chart i
  · rw [C.differential_apply (C.wedge α β) i hx, C.wedge_apply, C.wedge_apply,
      C.differential_apply α i hx, C.differential_apply β i hx]
    exact actualReal_extDeriv_continuousWedge (α.val i) (β.val i)
      ((C.smoothAt α i hx).differentiableAt (by simp))
      ((C.smoothAt β i hx).differentiableAt (by simp))
  · rw [(C.differential (p + q) (C.wedge α β)).property.2.1 i x hx,
      (C.wedge (C.differential p α) β).property.2.1 i x hx,
      (C.wedge α (C.differential q β)).property.2.1 i x hx, smul_zero]
    have hZero {m n : ℕ} (h : m = n) : (h ▸ (0 : ModelForm (Fin d → ℝ) m)) = 0 := by
      subst n
      rfl
    rw [hZero, add_zero]

/-- The wedge of closed orbifold chart forms is closed. -/
theorem differential_wedge_eq_zero {d p q : ℕ} (C : OpenSmoothChartArrows ι A (Fin d → ℝ))
    (α : C.forms p) (β : C.forms q)
    (hα : C.differential p α = 0) (hβ : C.differential q β = 0) :
    C.differential (p + q) (C.wedge α β) = 0 := by
  rw [C.differential_wedge α β, hα, hβ, zero_wedge, wedge_zero, smul_zero, add_zero, C.cast_zero]

/-- Changing the left closed representative by an actual exact form changes
the wedge by the differential of a compatible form of one degree less. -/
theorem wedge_differential_left {d p q : ℕ} (C : OpenSmoothChartArrows ι A (Fin d → ℝ))
    (α : C.forms p) (β : C.forms q) (hβ : C.differential q β = 0) :
    (Nat.add_right_comm p 1 q ▸ C.wedge (C.differential p α) β) =
      C.differential (p + q) (C.wedge α β) := by
  rw [C.differential_wedge α β, hβ, wedge_zero, smul_zero, add_zero]

/-- An actual exact form on the right gives an exact wedge with a closed
form, with the degree sign prescribed by the exterior algebra. -/
theorem wedge_differential_right {d p q : ℕ} (C : OpenSmoothChartArrows ι A (Fin d → ℝ))
    (α : C.forms p) (β : C.forms q) (hα : C.differential p α = 0) :
    C.wedge α (C.differential q β) =
      C.differential (p + q) ((((-1 : ℤˣ) ^ p)⁻¹) • C.wedge α β) := by
  let sign := (-1 : ℤˣ) ^ p
  have hD : C.differential (p + q) (C.wedge α β) = sign • C.wedge α (C.differential q β) := by
    rw [C.differential_wedge α β, hα, zero_wedge, C.cast_zero, zero_add]
  symm
  calc
    C.differential (p + q) (sign⁻¹ • C.wedge α β) =
        sign⁻¹ • C.differential (p + q) (C.wedge α β) := by
      simp only [Units.smul_def, map_zsmul]
    _ = _ := by rw [hD, smul_smul, inv_mul_cancel, one_smul]

end WP.Geometry.Cohomology.OpenSmoothChartArrows
