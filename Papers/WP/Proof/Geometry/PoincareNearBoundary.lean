import Papers.WP.Proof.Geometry.HoroballStripArea

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set Metric MeasureTheory
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

def shiftedHoroballStrip (a L Y : ℝ) : Set ℍ :=
  {z | z.re ∈ Ico a (a + L) ∧ Y < z.im}

def nearBoundaryRectangle (a L h : ℝ) : Set ℍ :=
  {z | z.re ∈ Ico a (a + L) ∧ z.im < h}

theorem measurePreserving_horizontal (a : ℝ) :
    MeasurePreserving (fun z : ℍ => a +ᵥ z) volume volume := by
  have hm : MeasurePreserving (fun z : ℍ => unipotent a • z) volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ (unipotent a)) volume
  simpa only [unipotent_smul] using hm

theorem volume_shiftedHoroballStrip (a L Y : ℝ) (hY : 0 < Y) :
    volume (shiftedHoroballStrip a L Y) = ENNReal.ofReal (L / Y) := by
  have hmeas : MeasurableSet (shiftedHoroballStrip a L Y) :=
    (measurableSet_Ico.preimage UpperHalfPlane.continuous_re.measurable).inter
      (isOpen_lt continuous_const UpperHalfPlane.continuous_im).measurableSet
  have he : (fun z : ℍ => a +ᵥ z) ⁻¹' shiftedHoroballStrip a L Y = horoballStrip L Y := by
    ext z
    change (((a +ᵥ z).re ∈ Ico a (a + L)) ∧ Y < (a +ᵥ z).im) ↔
      (z.re ∈ Ico 0 L ∧ Y < z.im)
    simp only [UpperHalfPlane.vadd_re, UpperHalfPlane.vadd_im, mem_Ico]
    constructor <;> rintro ⟨⟨h₁, h₂⟩, hy⟩ <;> refine ⟨⟨by linarith, by linarith⟩, hy⟩
  have h := (measurePreserving_horizontal a).measure_preimage hmeas.nullMeasurableSet
  rw [he, volume_horoballStrip L Y hY] at h
  exact h.symm

theorem volume_full_vertical_strip (a L : ℝ) (hL : 0 < L) :
    volume {z : ℍ | z.re ∈ Ico a (a + L)} = ⊤ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  let Y := L / ((r : ℝ) + 1)
  have hY : 0 < Y := div_pos hL (by positivity)
  have hsub : shiftedHoroballStrip a L Y ⊆ {z : ℍ | z.re ∈ Ico a (a + L)} :=
    fun _ hz => hz.1
  have hv := measure_mono (μ := volume) hsub
  rw [volume_shiftedHoroballStrip a L Y hY] at hv
  have hd : L / Y = (r : ℝ) + 1 := by dsimp only [Y]; field_simp
  rw [hd] at hv
  apply le_trans ?_ hv
  simpa only [ENNReal.ofReal_coe_nnreal] using
    ENNReal.ofReal_le_ofReal (show (r : ℝ) ≤ (r : ℝ) + 1 by linarith)

/-- Every positive-width, positive-height Euclidean rectangle meeting a real
boundary interval has infinite original Poincare area. The proof reuses the
actual L/Y strip area; no Klein Jacobian or new area measure is introduced. -/
theorem volume_nearBoundaryRectangle (a L h : ℝ) (hL : 0 < L) (hh : 0 < h) :
    volume (nearBoundaryRectangle a L h) = ⊤ := by
  by_contra hn
  have hcover : {z : ℍ | z.re ∈ Ico a (a + L)} ⊆
      nearBoundaryRectangle a L h ∪ shiftedHoroballStrip a L (h / 2) := by
    intro z hz
    by_cases hy : z.im < h
    · exact Or.inl ⟨hz, hy⟩
    · exact Or.inr ⟨hz, by have hi := le_of_not_gt hy; linarith⟩
  have hv := (measure_mono (μ := volume) hcover).trans (measure_union_le _ _)
  rw [volume_full_vertical_strip a L hL] at hv
  have ht : volume (shiftedHoroballStrip a L (h / 2)) ≠ ⊤ := by
    rw [volume_shiftedHoroballStrip a L (h / 2) (by positivity)]
    exact ENNReal.ofReal_ne_top
  exact (ne_of_lt (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hn,
    lt_top_iff_ne_top.mpr ht⟩)) (top_le_iff.mp hv)

end WP.Geometry.HyperbolicDirichlet
