import Papers.WP.Proof.Spectral.Cusps.CanonicalCofiniteAtlas
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.AtlasPrimitive

/-! On the original cofinite quotient, raising the cusp cutoffs leaves a compact
core and the same embedded period-one cusp charts. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Task2.CriticalMoving.Cusps

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : CuspAtlas Γ)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The original projection is injective on the actual period strip at any
height above the atlas cutoff. -/
theorem cusp_atlas_projection_injOn_raised_strip (j : Fin C.count)
    (Y : ℝ) (hY : C.height j ≤ Y) :
    InjOn (OrbitSurface.projection Γ)
      ((fun z : ℍ => C.scaling j • z) '' horoballStrip 1 Y) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ hEq
  let a : Cylinder (C.height j) := ⟨(z.re,z.im), hz.1, hY.trans_lt hz.2⟩
  let b : Cylinder (C.height j) := ⟨(w.re,w.im), hw.1, hY.trans_lt hw.2⟩
  have hz' : upperPoint z.re ⟨z.im, z.im_pos⟩ = z := by
    apply UpperHalfPlane.ext_re_im <;> simp [upperPoint]
  have hw' : upperPoint w.re ⟨w.im, w.im_pos⟩ = w := by
    apply UpperHalfPlane.ext_re_im <;> simp [upperPoint]
  have he : tailMap Γ (C.scaling j) (C.height j) (C.height_pos j) a =
      tailMap Γ (C.scaling j) (C.height j) (C.height_pos j) b := by
    change OrbitSurface.projection Γ (C.scaling j • upperPoint z.re ⟨z.im, z.im_pos⟩) =
      OrbitSurface.projection Γ (C.scaling j • upperPoint w.re ⟨w.im, w.im_pos⟩)
    rwa [hz', hw']
  have hab := C.injective j he
  have hp : z = w := by
    apply UpperHalfPlane.ext_re_im
    · exact congrArg (fun p : Cylinder (C.height j) => p.val.1) hab
    · exact congrArg (fun p : Cylinder (C.height j) => p.val.2) hab
  rw [hp]

private abbrev ClosedCuspBand (j : Fin C.count) (Y : ℝ) :=
  Icc (0 : ℝ) 1 × Icc (C.height j) Y

private def bandMap (j : Fin C.count) (Y : ℝ) (x : ClosedCuspBand Γ C j Y) :
    OrbitSurface Γ :=
  horocyclePoint Γ (C.scaling j) x.1.val ⟨x.2.val, (C.height_pos j).trans_le x.2.property.1⟩

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem isCompact_bandMap (j : Fin C.count) (Y : ℝ) :
    IsCompact (range (bandMap Γ C j Y)) := by
  apply isCompact_range
  apply (OrbitSurface.continuous_projection Γ).comp
  apply (continuous_const_smul (C.scaling j)).comp
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun x : ClosedCuspBand Γ C j Y =>
    (x.1.val : ℂ) + (x.2.val : ℂ) * Complex.I)
  fun_prop

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The complement of an actual compact set is covered by the raised original
cusp strips. The constructed compact set includes the original cutoff curves. -/
theorem exists_compact_compl_subset_raised_cusp_strips
    (Y : Fin C.count → ℝ) :
    ∃ K : Set (OrbitSurface Γ), IsCompact K ∧ Kᶜ ⊆
      ⋃ j, OrbitSurface.projection Γ ''
        ((fun z : ℍ => C.scaling j • z) '' horoballStrip 1 (Y j)) := by
  let K := C.core ∪ ⋃ j, range (bandMap Γ C j (Y j))
  refine ⟨K, C.compact_core.union (isCompact_iUnion fun j => isCompact_bandMap Γ C j (Y j)), ?_⟩
  intro p hp
  have hpC : p ∈ univ \ C.core := ⟨mem_univ p, fun h => hp (Or.inl h)⟩
  rw [C.exterior] at hpC
  obtain ⟨j, x, rfl⟩ := mem_iUnion.mp hpC
  have hx : Y j < x.val.2 := by
    by_contra! hn
    let t : ClosedCuspBand Γ C j (Y j) :=
      (⟨x.val.1, x.property.1.1, x.property.1.2.le⟩,
        ⟨x.val.2, x.property.2.le, hn⟩)
    exact hp (Or.inr (mem_iUnion.mpr ⟨j, t, rfl⟩))
  let z := upperPoint x.val.1 ⟨x.val.2, (C.height_pos j).trans x.property.2⟩
  have hRe : z.re = x.val.1 := by simp [z, upperPoint]
  have hIm : z.im = x.val.2 := by simp [z, upperPoint]
  apply mem_iUnion.mpr
  refine ⟨j, C.scaling j • z, ⟨z, ?_, rfl⟩, rfl⟩
  change z.re ∈ Ico 0 1 ∧ Y j < z.im
  rw [hRe, hIm]
  exact ⟨x.property.1, hx⟩

end WP.V5.Task2.CriticalMoving.Cusps
