import Papers.WP.Proof.Geometry.HyperbolicMetric

/-! The exact local lift of a simple sewn segment comes from its first
and last parts on one injective original quotient neighborhood. -/

noncomputable section
set_option autoImplicit false

open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.OrbitSurface

/-- Separate the compact middle of one simple projected period from the
sewn point. The whole local trace then lifts uniquely to the original
initial arc or to its terminal arc translated by the actual sewing deck. -/
theorem exists_actual_sewn_segment_local_trace
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (δ : Γ) (hδ : δ • a 0 = a ℓ)
    (hSimple : InjOn (projection Γ ∘ a) (Ico 0 ℓ)) (η : ℝ) (hη : 0 < η) :
    ∃ (ε : ℝ) (U : Set ℍ), 0 < ε ∧ ε < η ∧ 2 * ε < ℓ ∧ IsOpen U ∧ a 0 ∈ U ∧
      InjOn (projection Γ) U ∧ ∀ z ∈ U,
        projection Γ z ∈ (projection Γ ∘ a) '' Icc 0 ℓ ↔
          z ∈ a '' Icc 0 ε ∪ (fun t : ℝ => δ⁻¹ • a t) '' Icc (ℓ - ε) ℓ := by
  obtain ⟨r, hr, hIso⟩ := exists_ball_projection_isometry Γ (a 0)
  let B := ball (a 0) r
  have hInj : InjOn (projection Γ) B :=
    fun x hx y hy h => congrArg Subtype.val (hIso.injective
      (show projection Γ (⟨x,hx⟩ : B).val = projection Γ (⟨y,hy⟩ : B).val from h))
  let ε := min (η / 2) (min (ℓ / 4) (r / 2))
  have hε : 0 < ε := lt_min (half_pos hη) (lt_min (by positivity) (half_pos hr))
  have hεη : ε < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  have hεᵣ : ε < r := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr)
  have hεℓ : 2 * ε < ℓ := by
    have h := (min_le_right (η / 2) _).trans (min_le_left (ℓ / 4) (r / 2))
    change ε ≤ ℓ / 4 at h
    linarith only [h,hℓ]
  have hInv : δ⁻¹ • a ℓ = a 0 := by rw [← hδ, inv_smul_smul]
  have hStart {t : ℝ} (ht : t ∈ Icc 0 ε) : a t ∈ B := by
    change dist (a t) (a 0) < r
    rw [ha.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt hεᵣ
  have hFinish {t : ℝ} (ht : t ∈ Icc (ℓ - ε) ℓ) : δ⁻¹ • a t ∈ B := by
    change dist (δ⁻¹ • a t) (a 0) < r
    rw [← hInv, (isometry_action Γ δ⁻¹).dist_eq, ha.dist_eq, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr ht.2)]
    linarith only [ht.1,hεᵣ]
  let M := (projection Γ ∘ a) '' Icc ε (ℓ - ε)
  have hM : IsClosed M :=
    (isCompact_Icc.image ((continuous_projection Γ).comp ha.continuous)).isClosed
  have hM₀ : projection Γ (a 0) ∉ M := by
    rintro ⟨t, ht, he⟩
    have ht' : t ∈ Ico 0 ℓ := ⟨hε.le.trans ht.1, by linarith only [ht.2,hε]⟩
    have hEq := hSimple ht' ⟨le_refl _,hℓ⟩ he
    linarith only [hEq,ht.1,hε]
  let U := B ∩ (projection Γ) ⁻¹' Mᶜ
  refine ⟨ε, U, hε, hεη, hεℓ, isOpen_ball.inter (hM.isOpen_compl.preimage
    (continuous_projection Γ)), ⟨mem_ball_self hr,hM₀⟩, hInj.mono inter_subset_left, ?_⟩
  intro z hz
  constructor
  · rintro ⟨t, ht, he⟩
    by_cases hT : t ≤ ε
    · have heq := hInj (hStart ⟨ht.1,hT⟩) hz.1 he
      exact Or.inl ⟨t, ⟨ht.1,hT⟩, heq⟩
    · have hT' : ℓ - ε ≤ t := by
        by_contra! h
        exact hz.2 ⟨t, ⟨(lt_of_not_ge hT).le,h.le⟩,he⟩
      have hSame : projection Γ (δ⁻¹ • a t) = projection Γ z :=
        (projection_smul Γ δ⁻¹ (a t)).trans he
      have heq := hInj (hFinish ⟨hT',ht.2⟩) hz.1 hSame
      exact Or.inr ⟨t, ⟨hT',ht.2⟩, heq⟩
  · rintro (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)
    · exact ⟨t, ⟨ht.1,by linarith only [ht.2,hεℓ,hε]⟩, rfl⟩
    · exact ⟨t, ⟨by linarith only [ht.1,hεℓ,hε],ht.2⟩,
        (projection_smul Γ δ⁻¹ (a t)).symm⟩

end WP.Geometry.HyperbolicModel.OrbitSurface
