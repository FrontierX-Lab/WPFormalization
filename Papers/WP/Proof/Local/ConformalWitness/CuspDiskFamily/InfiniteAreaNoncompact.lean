import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.OpenCharts
import Papers.WP.Proof.Geometry.ActualCuspClassAreaBoundary

noncomputable section
open Set Complex Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The old part of an ENTIRE filled cusp chart is exactly the ORIGINAL
cusp region. Its original hyperbolic measure is retained. -/
theorem old_preimage_center_range (c : ParabolicCuspClass Γ) :
    oldPoint Γ ⁻¹' Set.range (centerChart Γ c) = cuspClassRegionAt Γ fillCut c := by
  rw [← Set.image_univ]
  rw [oldPoint_preimage_center_image]
  simp only [preimage_univ, image_univ, range_classDiskMap]

theorem old_area_center_range (c : ParabolicCuspClass Γ) :
    OrbitSurface.area Γ (oldPoint Γ ⁻¹' Set.range (centerChart Γ c)) =
      ENNReal.ofReal (2 * Real.sinh fillCut) := by
  rw [old_preimage_center_range]
  exact area_cuspClassRegionAt Γ fillCut (by norm_num) (by norm_num) c

/-- Every REAL filled point has an open neighborhood whose OLD physical
hyperbolic area is finite. New centers use actual finite-area cusp regions. -/
theorem exists_open_finite_old_area (p : FilledPoint Γ) :
    ∃ U : Set (FilledPoint Γ), p ∈ U ∧ IsOpen U ∧
      OrbitSurface.area Γ (oldPoint Γ ⁻¹' U) < ⊤ := by
  cases p with
  | inl x =>
    obtain ⟨V, hx, hVo, hVA⟩ := (OrbitSurface.area Γ).exists_isOpen_measure_lt_top x
    refine ⟨oldPoint Γ '' V, ⟨x, hx, rfl⟩, (oldPoint_isOpenMap Γ) V hVo, ?_⟩
    rwa [Set.preimage_image_eq V (show Function.Injective (oldPoint Γ) from Sum.inl_injective)]
  | inr c =>
    refine ⟨Set.range (centerChart Γ c), (newPoint_mem_center_range Γ c c).mpr rfl,
      (centerChart_isOpenEmbedding Γ c).isOpen_range, ?_⟩
    rw [old_area_center_range]
    exact ENNReal.ofReal_lt_top

/-- Compactness of the ACTUAL filled topology would force finite ORIGINAL
hyperbolic area, by a finite subcover of real finite-area neighborhoods.
No complete-metric or statistical input is assumed. -/
theorem compact_filled_implies_finite_old_area [CompactSpace (FilledPoint Γ)] :
    OrbitSurface.area Γ Set.univ < ⊤ := by
  choose U hmem hopen hfinite using exists_open_finite_old_area Γ
  have hcover : (Set.univ : Set (FilledPoint Γ)) ⊆ ⋃ p : FilledPoint Γ, U p := by
    intro p _
    exact Set.mem_iUnion.mpr ⟨p, hmem p⟩
  obtain ⟨t, ht⟩ := (isCompact_univ : IsCompact (Set.univ : Set (FilledPoint Γ))).elim_finite_subcover U hopen hcover
  have hOldCover : (Set.univ : Set (OrbitSurface Γ)) ⊆
      ⋃ p ∈ t, oldPoint Γ ⁻¹' U p := by
    intro x _
    have hx := ht (Set.mem_univ (oldPoint Γ x))
    simpa only [Set.mem_iUnion, Set.mem_preimage] using hx
  exact (measure_mono hOldCover).trans_lt
    (measure_biUnion_lt_top t.finite_toSet (fun p _ => hfinite p))

/-- Infinite ORIGINAL hyperbolic area makes this SAME actual cusp filling
noncompact. This is a proved deterministic implication, not a filling field. -/
theorem not_compact_filled_of_infinite_old_area (harea : OrbitSurface.area Γ Set.univ = ⊤) :
    ¬ CompactSpace (FilledPoint Γ) := by
  intro hcompact
  let : CompactSpace (FilledPoint Γ) := hcompact
  exact (compact_filled_implies_finite_old_area Γ).ne harea

end WP.V5.Local.ConformalWitness.CuspDiskFamily
