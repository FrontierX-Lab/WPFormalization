import Papers.WP.Proof.Geometry.ActualCuspArea

/-! The physical vertical projection of a cusp preserves its full area as
boundary arclength, with the actual horizontal hyperbolic normalization. -/

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane ENNReal MatrixGroups
open Set MeasureTheory Function

namespace WP.Geometry.HyperbolicCusps

/-- The true horizontal marginal of Poincaré area on the physical cusp
period is Euclidean length divided by the boundary height. -/
theorem map_horizontal_horoballStrip (L Y : ℝ) (hY : 0 < Y) :
    Measure.map UpperHalfPlane.re (volume.restrict (horoballStrip L Y)) =
      ENNReal.ofReal (1 / Y) • volume.restrict (Ico 0 L) := by
  ext U hU
  rw [Measure.map_apply UpperHalfPlane.continuous_re.measurable hU,
    Measure.restrict_apply (UpperHalfPlane.continuous_re.measurable hU),
    Measure.smul_apply, Measure.restrict_apply hU]
  have hPre : UpperHalfPlane.coe ''
      (UpperHalfPlane.re ⁻¹' U ∩ horoballStrip L Y) =
      Complex.measurableEquivRealProd.symm '' ((U ∩ Ico 0 L) ×ˢ Ioi Y) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(w.re, w.im), ⟨⟨hw.1, hw.2.1⟩, hw.2.2⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨⟨p.1, p.2⟩, hY.trans hp.2⟩, ⟨hp.1.1, hp.1.2, hp.2⟩, rfl⟩
  rw [UpperHalfPlane.volume_eq_lintegral, hPre,
    ← Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
  simp_rw [WP.Geometry.HyperbolicArea.density_eq_ofReal]
  change (∫⁻ p : ℝ × ℝ in (U ∩ Ico 0 L) ×ˢ Ioi Y,
    ENNReal.ofReal (1 / p.2 ^ 2) ∂volume.prod volume) = _
  rw [setLIntegral_prod _ (by fun_prop)]
  simp only [lintegral_inverse_square_height Y hY, lintegral_const, Measure.restrict_apply_univ,
    smul_eq_mul]

open HyperbolicModel

/-- The boundary point over the real coordinate of the chosen physical cusp
frame. The restriction to one full period handles the cyclic seam. -/
def physicalHorocyclePoint (Γ : Subgroup SL(2, ℝ)) (P : SL(2, ℝ)) (Y : ℝ)
    (hY : 0 < Y) (x : ℝ) : OrbitSurface Γ :=
  OrbitSurface.projection Γ (P • (⟨⟨x, Y⟩, hY⟩ : ℍ))

theorem continuous_physicalHorocyclePoint (Γ : Subgroup SL(2, ℝ))
    (P : SL(2, ℝ)) (Y : ℝ) (hY : 0 < Y) :
    Continuous (physicalHorocyclePoint Γ P Y hY) := by
  apply (OrbitSurface.continuous_projection Γ).comp
  apply (Homeomorph.smul P : ℍ ≃ₜ ℍ).continuous.comp
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  have h : Continuous (fun x : ℝ => (x : ℂ) + (Y : ℂ) * Complex.I) := by fun_prop
  convert h using 1
  funext x
  apply Complex.ext <;> simp

/-- Riemannian boundary arclength on the actual constant-height horocycle.
In the original frame the line element is `dx/Y`. -/
def physicalHorocycleArclength (Γ : Subgroup SL(2, ℝ)) (P : SL(2, ℝ)) (L Y : ℝ)
    (hY : 0 < Y) : Measure (OrbitSurface Γ) :=
  Measure.map (physicalHorocyclePoint Γ P Y hY)
    (ENNReal.ofReal (1 / Y) • volume.restrict (Ico 0 L))

/-- On the original surface, the projection of a single actual embedded cusp
carries its entire area to the boundary horocycle. The premise on `T` states
its geometric value along this cusp, independently of the other cusps. -/
theorem projected_actual_cusp_area_eq_arclength
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (P : SL(2, ℝ)) (L Y : ℝ) (hY : 0 < Y)
    (hInj : InjOn (OrbitSurface.projection Γ) ((fun z : ℍ => P • z) '' horoballStrip L Y))
    (T : OrbitSurface Γ → OrbitSurface Γ) (hT : Measurable T)
    (hVertical : ∀ z ∈ horoballStrip L Y,
      T (OrbitSurface.projection Γ (P • z)) = physicalHorocyclePoint Γ P Y hY z.re) :
    Measure.map T ((OrbitSurface.area Γ).restrict
      (OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' horoballStrip L Y))) =
      physicalHorocycleArclength Γ P L Y hY := by
  let e : ℍ ≃ₜ ℍ := Homeomorph.smul P
  let S := horoballStrip L Y
  have hS := measurableSet_horoballStrip L Y
  have hFrame : MeasurePreserving e volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ P) volume
  have hFrame' : MeasurePreserving e (volume.restrict S) (volume.restrict (e '' S)) := by
    have hMap := e.measurableEmbedding.restrict_map volume (e '' S)
    rw [hFrame.map_eq, Set.preimage_image_eq _ e.injective] at hMap
    exact ⟨e.continuous.measurable, hMap.symm⟩
  have hQ := OrbitSurface.measurePreserving_projection_area_restrict Γ
    (e.measurableEmbedding.measurableSet_image.mpr hS) hInj
  have hCompose := hQ.comp hFrame'
  have hPoint := (continuous_physicalHorocyclePoint Γ P Y hY).measurable
  have hEq : T ∘ OrbitSurface.projection Γ ∘ e =ᵐ[volume.restrict S]
      physicalHorocyclePoint Γ P Y hY ∘ UpperHalfPlane.re := by
    filter_upwards [ae_restrict_mem hS] with z hz
    exact hVertical z hz
  change Measure.map T ((OrbitSurface.area Γ).restrict
    (OrbitSurface.projection Γ '' (e '' S))) = _
  rw [← hCompose.map_eq, Measure.map_map hT hCompose.measurable, Measure.map_congr hEq,
    ← Measure.map_map hPoint UpperHalfPlane.continuous_re.measurable,
    map_horizontal_horoballStrip _ _ hY]
  rfl

/-- Formula (21.1) on a surface endowed with its disjoint embedded
length-one cusp charts and the indicated measurable vertical retraction.
The cusp bodies are removed only from the intrinsic area component. -/
theorem projected_unit_cusp_area
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    {ι : Type*} [Countable ι] (P : ι → SL(2, ℝ))
    (hInj : ∀ i, InjOn (OrbitSurface.projection Γ)
      ((fun z : ℍ => P i • z) '' horoballStrip 1 1))
    (hDis : Pairwise (Disjoint on
      (fun i => OrbitSurface.projection Γ '' ((fun z : ℍ => P i • z) '' horoballStrip 1 1))))
    (T : OrbitSurface Γ → OrbitSurface Γ) (hT : Measurable T)
    (hVertical : ∀ i z, z ∈ horoballStrip 1 1 →
      T (OrbitSurface.projection Γ (P i • z)) =
        physicalHorocyclePoint Γ (P i) 1 (by norm_num) z.re)
    (hId : ∀ x, (∀ i, x ∉ OrbitSurface.projection Γ ''
      ((fun z : ℍ => P i • z) '' horoballStrip 1 1)) → T x = x) :
    let C (i : ι) := OrbitSurface.projection Γ '' ((fun z : ℍ => P i • z) '' horoballStrip 1 1)
    Measure.map T (OrbitSurface.area Γ) =
      (OrbitSurface.area Γ).restrict (⋃ i, C i)ᶜ +
        Measure.sum (fun i => physicalHorocycleArclength Γ (P i) 1 1 (by norm_num)) := by
  dsimp only
  let C (i : ι) := OrbitSurface.projection Γ '' ((fun z : ℍ => P i • z) '' horoballStrip 1 1)
  let S := (⋃ i, C i)ᶜ
  let μ := OrbitSurface.area Γ
  have hC (i : ι) : MeasurableSet (C i) := by
    apply MeasurableSet.image_of_continuousOn_injOn _ (OrbitSurface.continuous_projection Γ).continuousOn (hInj i)
    exact (Homeomorph.smul (P i) : ℍ ≃ₜ ℍ).measurableEmbedding.measurableSet_image.mpr
      (measurableSet_horoballStrip 1 1)
  have hS : MeasurableSet S := (MeasurableSet.iUnion hC).compl
  have hEq (i : ι) : Measure.map T (μ.restrict (C i)) =
      physicalHorocycleArclength Γ (P i) 1 1 (by norm_num) :=
    projected_actual_cusp_area_eq_arclength Γ (P i) 1 1 (by norm_num) (hInj i) T hT (hVertical i)
  ext V hV
  change Measure.map T μ V = (μ.restrict S + Measure.sum
    (fun i => physicalHorocycleArclength Γ (P i) 1 1 (by norm_num))) V
  rw [Measure.map_apply hT hV, Measure.add_apply, Measure.restrict_apply hV, Measure.sum_apply _ hV]
  have hpart : T ⁻¹' V = (V ∩ S) ∪ ⋃ i, (T ⁻¹' V ∩ C i) := by
    ext x
    constructor
    · intro hx
      by_cases h : x ∈ S
      · left
        have he := hId x (fun i hi => h (mem_iUnion.mpr ⟨i, hi⟩))
        exact ⟨he ▸ hx, h⟩
      · right
        have hmem : x ∈ ⋃ i, C i := by simpa [S] using h
        obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
        exact mem_iUnion.mpr ⟨i, hx, hi⟩
    · rintro (⟨hx, hSx⟩ | hx)
      · change T x ∈ V
        rwa [hId x (fun i hi => hSx (mem_iUnion.mpr ⟨i, hi⟩))]
      · obtain ⟨i, hi, _⟩ := mem_iUnion.mp hx
        exact hi
  have hB (i : ι) : MeasurableSet (T ⁻¹' V ∩ C i) := (hT hV).inter (hC i)
  have hdis : Disjoint (V ∩ S) (⋃ i, (T ⁻¹' V ∩ C i)) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨i, _, hi⟩ := mem_iUnion.mp hy
    exact hx.2 (mem_iUnion.mpr ⟨i, hi⟩)
  have hPair : Pairwise (Disjoint on (fun i => T ⁻¹' V ∩ C i)) :=
    fun _ _ hij => (hDis hij).mono inter_subset_right inter_subset_right
  rw [hpart, measure_union hdis (MeasurableSet.iUnion hB), measure_iUnion hPair hB]
  congr 1
  apply tsum_congr
  intro i
  rw [← hEq i, Measure.map_apply hT hV, Measure.restrict_apply (hT hV)]

end WP.Geometry.HyperbolicCusps
