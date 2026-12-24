import Papers.WP.Proof.AlgebraicGeometry.ActualCrossingCoordinateSegment

/-! Quadratic product bounds for smooth functions and their logarithmic derivatives. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Crossing

open Filter Metric
open scoped _root_.Topology ContDiff

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {s : Finset (Fin d)} {f : Model d → E}

theorem DoubleZero.subset {t : Finset (Fin d)} (h : DoubleZero s f) (ht : t ⊆ s) :
    DoubleZero t f :=
  h.mono fun _ hx i hi => hx i (ht hi)

theorem DoubleZero.bound (h : DoubleZero s f) (hr : LocallySmooth f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ x in 𝓝 (0 : Model d), ‖f x‖ ≤ B * product s x := by
  induction s using Finset.induction_on generalizing E with
  | empty =>
    refine ⟨‖f 0‖+1,by positivity,?_⟩
    have hv : ContinuousAt (fun x => ‖f x‖) 0 := hr.self_of_nhds.continuousAt.norm
    filter_upwards [hv.eventually (gt_mem_nhds (lt_add_one ‖f 0‖))] with x hx
    simpa [product] using (show ‖f x‖ ≤ ‖f 0‖ + 1 from le_of_lt hx)
  | @insert j s hj ih =>
    have hg := (h.subset (Finset.subset_insert j s)).along hr hj
    obtain ⟨B,hB,hg'⟩ := ih (hg.along (hr.along j) hj) ((hr.along j).along j)
    have hz : ∀ᶠ x in 𝓝 (0 : Model d), x j = 0 → part j f x = 0 := by
      filter_upwards [h] with x hx e
      unfold part
      rw [(hx j (Finset.mem_insert_self _ _) e).2]
      rfl
    have h₁ := along_bound hj (hr.along j) hz (m := 0) hB (by simpa using hg')
    have hf := along_bound hj hr
      (h.mono fun _ hx e => (hx j (Finset.mem_insert_self _ _) e).1) hB h₁
    refine ⟨B,hB,?_⟩
    filter_upwards [hf] with x hx
    simpa only [product,Finset.prod_insert hj,mul_assoc,mul_left_comm,mul_comm] using hx

theorem DoubleZero.weighted (h : DoubleZero s f) (hr : LocallySmooth f) (j : Fin d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ x in 𝓝 (0 : Model d),
      ‖part j f x‖ * (if j ∈ s then ‖x j‖ else 1) ≤ B * product s x := by
  by_cases hj : j ∈ s
  · let t := s.erase j
    have ht : j ∉ t := Finset.notMem_erase _ _
    have hg := (h.subset (Finset.erase_subset j s)).along hr ht
    obtain ⟨B,hB,hg'⟩ := (hg.along (hr.along j) ht).bound ((hr.along j).along j)
    have hz : ∀ᶠ x in 𝓝 (0 : Model d), x j = 0 → part j f x = 0 := by
      filter_upwards [h] with x hx e
      unfold part
      rw [(hx j hj e).2]
      rfl
    have h₁ := along_bound ht (hr.along j) hz (m := 0) hB (by simpa using hg')
    refine ⟨B,hB,?_⟩
    filter_upwards [h₁] with x hx
    rw [ite_eq_left hj]
    apply (mul_le_mul_of_nonneg_right hx (norm_nonneg (x j))).trans
    have he : product s x = ‖x j‖ ^ 2 * product t x :=
      (Finset.mul_prod_erase s (fun i => ‖x i‖ ^ 2) hj).symm
    rw [he]
    exact le_of_eq (by ring)
  · simpa only [ite_eq_right hj,mul_one] using (h.along hr hj).bound (hr.along j)

theorem double_of_nonneg {u : Model d → ℝ} (hu : ∀ᶠ x in 𝓝 (0 : Model d), 0 ≤ u x)
    (h : ∀ᶠ x in 𝓝 (0 : Model d), ∀ i ∈ s, x i = 0 → u x = 0) : DoubleZero s u := by
  filter_upwards [h,eventually_eventually_nhds.mpr hu] with x hx hv i hi e
  have hm : IsLocalMin u x := by
    filter_upwards [hv] with y hy
    rwa [hx i hi e]
  exact ⟨hx i hi e,hm.fderiv_eq_zero⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Crossing
