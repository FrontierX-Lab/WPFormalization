import Papers.WP.Proof.Geometry.ActualSewnSegmentTraceGerm
import Papers.WP.Proof.Geometry.ActualFirstExteriorArc.Surgery
import Papers.WP.Proof.Geometry.ActualFiniteCutGeodesicConvexity

/-! The two sewn branches in the local chart are precisely the appropriate
halves of their original complete affine geodesic lines. -/

noncomputable section
set_option autoImplicit false

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.OrbitSurface

open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.V5.Stage1.FirstExteriorArc WP.Geometry.HyperbolicModel.FiniteCut

private theorem affine_at_middle_opposite_signs (b : ℂ →ᴬ[ℝ] ℝ)
    (a : ℝ → ℍ) (ha : Isometry a) {s t u : ℝ} (hs : s < t) (hu : t < u)
    (h0 : b (klein (a t)) = 0) :
    (0 < b (klein (a s)) ↔ b (klein (a u)) < 0) ∧
      (b (klein (a s)) < 0 ↔ 0 < b (klein (a u))) := by
  have ht : t ∈ uIcc s u := by rw [uIcc_of_le (hs.trans hu).le]; exact ⟨hs.le,hu.le⟩
  have hb := metric_between_mem_klein_segment (a s) (a u) (a t)
    (isometric_triangle_eq a ha s t u ht)
  have hS : klein (a s) ≠ klein (a t) := fun h => hs.ne (ha.injective (klein_injective h))
  have hU : klein (a u) ≠ klein (a t) := fun h => hu.ne' (ha.injective (klein_injective h))
  obtain ⟨r, v, hr, hv, hvsum, hcomb⟩ := mem_openSegment_of_ne_left_right hS hU hb
  have hF := Convex.combo_affine_apply (f := b.toAffineMap)
    (x := klein (a s)) (y := klein (a u)) hvsum
  change b (r • klein (a s) + v • klein (a u)) =
    r * b (klein (a s)) + v * b (klein (a u)) at hF
  rw [hcomb,h0] at hF
  have hNeg := eq_neg_of_add_eq_zero_left hF.symm
  have hNegLeft (R : ℝ) : r * R < 0 ↔ R < 0 := by
    calc
      r * R < 0 ↔ r * R < r * 0 := by rw [mul_zero]
      _ ↔ R < 0 := mul_lt_mul_iff_right₀ hr
  have hNegRight (R : ℝ) : v * R < 0 ↔ R < 0 := by
    calc
      v * R < 0 ↔ v * R < v * 0 := by rw [mul_zero]
      _ ↔ R < 0 := mul_lt_mul_iff_right₀ hv
  constructor
  · rw [← mul_pos_iff_of_pos_left hr, hNeg, neg_pos, hNegRight]
  · rw [← hNegLeft, hNeg, neg_lt_zero, mul_pos_iff_of_pos_left hv]

/-- Signed half-lines read the entire physical projected trace near the
actual seam, with a single injective original quotient chart. -/
theorem exists_actual_sewn_segment_signed_line_trace
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (δ : Γ) (hδ : δ • a 0 = a ℓ)
    (hSimple : InjOn (projection Γ ∘ a) (Ico 0 ℓ))
    (b : ℂ →ᴬ[ℝ] ℝ) (hZero : b (klein (a 0)) = 0) (η : ℝ) (hη : 0 < η)
    (hStart : ∀ t ∈ Ioo 0 η, b (klein (a t)) < 0)
    (hEnd : ∀ t ∈ Ioo (ℓ - η) ℓ, 0 < b (klein (δ⁻¹ • a t))) :
    ∃ U : Set ℍ, IsOpen U ∧ a 0 ∈ U ∧ InjOn (projection Γ) U ∧
      ∀ z ∈ U, projection Γ z ∈ (projection Γ ∘ a) '' Icc 0 ℓ ↔
        (z ∈ range a ∧ b (klein z) ≤ 0) ∨
          (z ∈ range (fun t : ℝ => δ⁻¹ • a t) ∧ 0 ≤ b (klein z)) := by
  obtain ⟨ε, V, hε, hεη, _, hV, hV₀, hVinj, hTrace⟩ :=
    exists_actual_sewn_segment_local_trace Γ a ha ℓ hℓ δ hδ hSimple η hη
  let A (t : ℝ) := δ⁻¹ • a t
  have hA : Isometry A := (isometry_action Γ δ⁻¹).comp ha
  have hInv : A ℓ = a 0 := by change δ⁻¹ • a ℓ = _; rw [← hδ, inv_smul_smul]
  let M₀ := a '' (Ioo (-ε) ε)ᶜ
  let M₁ := A '' (Ioo (ℓ - ε) (ℓ + ε))ᶜ
  have hM₀ : IsClosed M₀ := ha.isClosedEmbedding.isClosedMap _ isOpen_Ioo.isClosed_compl
  have hM₁ : IsClosed M₁ := hA.isClosedEmbedding.isClosedMap _ isOpen_Ioo.isClosed_compl
  have hAvoid₀ : a 0 ∉ M₀ := by
    rintro ⟨t,ht,he⟩
    have he₀ := ha.injective he
    exact ht (he₀ ▸ (show 0 ∈ Ioo (-ε) ε from ⟨neg_lt_zero.mpr hε,hε⟩))
  have hAvoid₁ : a 0 ∉ M₁ := by
    rintro ⟨t,ht,he⟩
    have he₁ := hA.injective (he.trans hInv.symm)
    apply ht
    rw [he₁]
    exact ⟨sub_lt_self ℓ hε, lt_add_of_pos_right _ hε⟩
  let U := V ∩ M₀ᶜ ∩ M₁ᶜ
  refine ⟨U, (hV.inter hM₀.isOpen_compl).inter hM₁.isOpen_compl,
    ⟨⟨hV₀,hAvoid₀⟩,hAvoid₁⟩, hVinj.mono (inter_subset_left.trans inter_subset_left),
    fun w hw => (hTrace w hw.1.1).trans ?_⟩
  constructor
  · rintro (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)
    · refine Or.inl ⟨mem_range_self t,?_⟩
      rcases ht.1.eq_or_lt with h | h
      · rw [← h, hZero]
      · exact (hStart t ⟨h,ht.2.trans_lt hεη⟩).le
    · refine Or.inr ⟨mem_range_self t,?_⟩
      change 0 ≤ b (klein (A t))
      rcases ht.2.eq_or_lt with h | h
      · rw [h, hInv, hZero]
      · exact (hEnd t ⟨(sub_lt_sub_left hεη ℓ).trans_le ht.1, h⟩).le
  · rintro (⟨⟨t,rfl⟩,h⟩ | ⟨⟨t,rfl⟩,h⟩)
    · have ht : t ∈ Ioo (-ε) ε := by
        by_contra hn
        exact hw.1.2 ⟨t,hn,rfl⟩
      have ht0 : 0 ≤ t := by
        by_contra! hn
        have hP := hStart (η / 2) ⟨half_pos hη,half_lt_self hη⟩
        exact (not_lt_of_ge h) ((affine_at_middle_opposite_signs b a ha hn
          (half_pos hη) hZero).1.mpr hP)
      exact Or.inl ⟨t,⟨ht0,ht.2.le⟩,rfl⟩
    · have ht : t ∈ Ioo (ℓ - ε) (ℓ + ε) := by
        by_contra hn
        exact hw.2 ⟨t,hn,rfl⟩
      have ht1 : t ≤ ℓ := by
        by_contra! hn
        have hs : ℓ - η / 2 ∈ Ioo (ℓ - η) ℓ := by
          exact ⟨by linarith only [hη], sub_lt_self ℓ (half_pos hη)⟩
        have hP := hEnd _ hs
        have h0 : b (klein (A ℓ)) = 0 := by rw [hInv,hZero]
        exact (not_lt_of_ge h) ((affine_at_middle_opposite_signs b A hA hs.2 hn h0).1.mp hP)
      exact Or.inr ⟨t,⟨ht.1.le,ht1⟩,rfl⟩

end WP.Geometry.HyperbolicModel.OrbitSurface
