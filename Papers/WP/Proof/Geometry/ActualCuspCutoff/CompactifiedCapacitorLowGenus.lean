import Papers.WP.Proof.Geometry.ActualCuspCutoff.CompactifiedCapacitorCount
import Papers.WP.Proof.Spectral.Cusps.ActualCuspAtlasNoncompact
import Papers.WP.Proof.Geometry.ActualCompleteGeometricPrimitiveCount

/-! The deterministic linear count in the genus range stated in §14.5. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Spectral.PlanarCutoffs

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.ShortCollarSelection
open WP.V5.Task2.CriticalMoving ActualOperator PartialSpectral

/-- For a fixed subquarter threshold, the original surface has at least
floor(d n) positive eigenvalues whenever g+1 ≤ d n and n ≥ 4.
In particular this applies eventually along every g=o(n) family. -/
theorem original_low_genus_deterministic_count
    (hCap : ∀ g, ClosedStandardBoundaryCapping g)
    (hRef : ClassicalClosedConformalReference)
    (hCapacitors : ClassicalCompactConformalCapacitors)
    (ε : ℝ) (hε : 0 < ε) (hε4 : ε < 1/4) :
    ∃ d : ℝ, 0 < d ∧
    ∀ {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n) (g : ℕ),
      letI : DiscreteTopology C.lift.group := C.discrete
      letI : IsCancelSMul C.lift.group ℍ := C.free
      ∀ hf : OrbitSurface.area C.lift.group univ ≠ ⊤,
      geometricGenus C.lift.group hf = g →
      4 ≤ n → (g:ℝ)+1 ≤ d*(n:ℝ) →
      (⌊d*(n:ℝ)⌋₊ : ℝ≥0∞) ≤
        pointSpectralMeasure
          (laplacian C.lift.group (closedDifferentialGraph_singleValued C.lift.group)) (Ioc 0 ε) := by
  obtain ⟨B,hB,hVar⟩ := original_complete_cusp_variational_bound hCap hRef hCapacitors
  let d := ε*Real.pi/(4*B)
  have hd : 0 < d := by dsimp [d]; positivity [Real.pi_pos]
  refine ⟨d,hd,?_⟩
  intro Γ n C g
  let : DiscreteTopology C.lift.group := C.discrete
  let : IsCancelSMul C.lift.group ℍ := C.free
  intro hf hg hn hgSmall
  let S := C.lift.group
  let hG := closedDifferentialGraph_singleValued S
  let a := (ActualPDE.surfaceArea S univ).toReal
  let j := ⌊d*(n:ℝ)⌋₊
  have hN : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hCount : cuspNumber S = n := by
    rw [cuspNumber,←Nat.card_congr (C.labels.trans (sourceCuspEquiv C)),Nat.card_fin]
  have hArea : a = 2*Real.pi*(2*(g:ℝ)-2+(n:ℝ)) := by
    change (OrbitSurface.area S univ).toReal = _
    rw [actual_area_genus_cusps S hf,hg,hCount,ENNReal.toReal_ofReal]
    exact mul_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) g])
  have hLower : Real.pi*(n:ℝ) ≤ a := by
    rw [hArea]
    have hh : (n:ℝ) ≤ 2*(2*(g:ℝ)-2+(n:ℝ)) := by
      linarith [Nat.cast_nonneg (α := ℝ) g]
    calc
      _ ≤ Real.pi * (2*(2*(g:ℝ)-2+(n:ℝ))) :=
        mul_le_mul_of_nonneg_left hh Real.pi_pos.le
      _ = _ := by ring
  have hna : (0:ℝ) < n := by linarith
  have ha : 0 < a := (mul_pos Real.pi_pos hna).trans_le hLower
  have hj : (j:ℝ) ≤ d*(n:ℝ) := Nat.floor_le (mul_nonneg hd.le hna.le)
  have hBdn : B * (2 * (d*(n:ℝ))) = ε * Real.pi * (n:ℝ) / 2 := by
    dsimp [d]
    field_simp [hB.ne']
    ring
  have hTarget : B*((g:ℝ)+(j:ℝ)+1) < ε*a := calc
    _ ≤ B*(2*(d*(n:ℝ))) := mul_le_mul_of_nonneg_left (by linarith) hB.le
    _ = ε*Real.pi*(n:ℝ)/2 := hBdn
    _ < ε*(Real.pi*(n:ℝ)) := by
      have hpos := mul_pos hε (mul_pos Real.pi_pos hna)
      rw [←mul_assoc] at hpos ⊢
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hLower hε.le
  have hv := hVar C g j hf hg
  have haEq : ENNReal.ofReal a = ActualPDE.surfaceArea S univ := ENNReal.ofReal_toReal hf
  have ht : originalClosedVariationalLevel S hG j < ENNReal.ofReal ε := by
    have hgeom := hv.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hε ha)).mpr hTarget)
    rw [ENNReal.ofReal_mul hε.le,haEq] at hgeom
    by_contra! h
    exact (not_le_of_gt hgeom) (mul_le_mul_left h _)
  have hLab : C.atlas.count = n := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr C.labels).symm
  have hnc := Cusps.actual_noncompact_of_positive_cusp_atlas S C.atlas
    (by rw [hLab]; omega)
  let : IsFiniteMeasure (ActualPDE.surfaceArea S) := ⟨hf.lt_top⟩
  exact original_positive_count_of_variational_level_lt S hG hnc j ε hε hε4 ht

end WP.V5.Spectral.PlanarCutoffs
