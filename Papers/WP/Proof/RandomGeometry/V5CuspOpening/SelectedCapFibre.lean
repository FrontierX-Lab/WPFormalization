import Papers.WP.Proof.RandomGeometry.V5CuspOpening.BadCapTransfer
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapWaistIndex

/-! The P.3 opening error proved on the exact selected child fibre
and on its original indexed WP measure. The chart supplies the sole
physical cutoff-success inclusion on this actual labelled fibre. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups
universe u v w z

namespace WP.V5.DenseCapCount
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry OpeningHead
open WP.V5.CuspOpening WP.V5.DenseGeometry

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : AmbientRealization H} {hc : CompleteAmbient A}
  (T : MulticurveTopology.{u,v,w,z} G H)

/-- The exact selected-cap error needs only the genuine degree-one
map and its dominance in the original fixed-fibre WP measure. -/
theorem actual_opened_cap_child_fibre_bad_probability_of_dominated :
    ∃ C : ℝ, 0 < C ∧
    ∀ (g n N : ℕ), 2 ≤ N → ∀ (B : SourceBundle A hc)
    (hs : WP.Stable 0 (N+2)) (W : ClassicalWPTypeSource B 0 (N+2) hs)
    (F : ClassicalFiniteGeometrySource) (D : ClassicalFiniteWPDictionary B N hs W F)
    (o : OriginalCapOrbit T (g:=g) (n:=n) (k:=N+1)) (x : PositiveLengths 1),
    ∀ (opening : G.Moduli 0 (N+2) (fun _=>0) → OriginalCapFibre T o x), Measurable opening →
    let S := T.cut o.val
    let c := originalCapOrbitChild T o
    let ν := G.wpMeasure (S.genus c) (S.boundaryCount c) (S.boundaryLengths x.val c)
    Measure.map opening (G.wpMeasure 0 (N+2) (fun _=>0)) ≤ ν →
    ∀ (oldBad : Set (G.Moduli 0 (N+2) (fun _ => 0))) (bad : Set (OriginalCapFibre T o x)),
    MeasurableSet bad → ∀ (p h : ℝ), 0 ≤ p → 2 ≤ h →
    wpProbability G 0 (N+2) oldBad ≤ ENNReal.ofReal p →
    opening ⁻¹' bad ⊆
      oldBad ∪ {X | h < originalWPNormalizedTileHeight D X} →
    (ν univ)⁻¹ * ν bad ≤ ENNReal.ofReal (p+C/h^2+(x.val 0)^2/16) := by
  obtain ⟨C,hC,hEstimate⟩ := actual_opened_cap_bad_probability_of_dominated (A:=A)
  refine ⟨C,hC,?_⟩
  intro g n N hN B hs W F D o x opening hOpening
  dsimp only
  intro hDom oldBad bad hBad p h hp hh hOld hOpen
  let S := T.cut o.val
  let c := originalCapOrbitChild T o
  let ν := G.wpMeasure (S.genus c) (S.boundaryCount c) (S.boundaryLengths x.val c)
  have hLength (i : Fin (S.boundaryCount c)) : 0 ≤ S.boundaryLengths x.val c i := by
    change 0 ≤ (T.cut o.val).boundaryLengths x.val (originalCapOrbitChild T o) i
    rw [original_cap_child_boundary_lengths_at_waist]
    exact one_boundary_lengths_at_nonnegative _ (x.property 0).le i
  have hFin : ν univ ≠ ⊤ := G.finite_volume _ _ _ (T.cut_stable o.val c) hLength
  have hDef := original_cap_child_opening_quadratic_defect T (by omega : 2≤N+1) o x
  have hCount : S.boundaryCount c = N+2 := original_cap_orbit_child_boundary_count T o
  dsimp only at hDef
  have hDef' : 0 ≤ 1-cuspVolume G 0 (N+2)/(ν univ).toReal ∧
      1-cuspVolume G 0 (N+2)/(ν univ).toReal ≤ (x.val 0)^2/16 := by
    change 0 ≤ 1-cuspVolume G 0 (N+2) /
      wpVolume G (S.genus c) (S.boundaryCount c) (S.boundaryLengths x.val c) ∧ _
    have he : cuspVolume G 0 (N+2) = cuspVolume G 0 (S.boundaryCount c) := by rw [hCount]
    simpa only [he,wpVolume,ν] using hDef
  exact hEstimate (OriginalCapFibre T o x) N hN B hs W F D (x.val 0)
    opening hOpening ν hFin hDom hDef' oldBad bad hBad p h hp hh hOld hOpen

/-- The minimal actual positive-chart input at the original selected
waist is domination of the raw labeled binary-tree pushforward. No
realization of the higher-degree sectors enters the exact fibre bound. -/
theorem actual_opened_cap_child_fibre_bad_probability_of_degree_one_chart :
    ∃ C : ℝ, 0 < C ∧
    ∀ (g n N : ℕ), 2 ≤ N → ∀ (B : SourceBundle A hc)
    (hs : WP.Stable 0 (N+2)) (W : ClassicalWPTypeSource B 0 (N+2) hs)
    (F : ClassicalFiniteGeometrySource) (D : ClassicalFiniteWPDictionary B N hs W F)
    (o : OriginalCapOrbit T (g:=g) (n:=n) (k:=N+1)) (x : PositiveLengths 1),
    ∀ (realize : FiniteTree × Equiv.Perm (Fin N) → OriginalCapFibre T o x), Measurable realize →
    let S := T.cut o.val
    let c := originalCapOrbitChild T o
    let ν := G.wpMeasure (S.genus c) (S.boundaryCount c) (S.boundaryLengths x.val c)
    labelledChartConstant N • Measure.map realize (labelledCellSum N) ≤ ν →
    ∀ (oldBad : Set (G.Moduli 0 (N+2) (fun _ => 0))) (bad : Set (OriginalCapFibre T o x)),
    MeasurableSet bad → ∀ (p h : ℝ), 0 ≤ p → 2 ≤ h →
    wpProbability G 0 (N+2) oldBad ≤ ENNReal.ofReal p →
    (realize ∘ D.encode) ⁻¹' bad ⊆ oldBad ∪ {X | h < originalWPNormalizedTileHeight D X} →
    (ν univ)⁻¹ * ν bad ≤ ENNReal.ofReal (p+C/h^2+(x.val 0)^2/16) := by
  obtain ⟨C,hC,hBound⟩ := actual_opened_cap_child_fibre_bad_probability_of_dominated T
  refine ⟨C,hC,?_⟩
  intro g n N hN B hs W F D o x realize hRealize
  dsimp only
  intro hDom
  apply hBound g n N hN B hs W F D o x (realize ∘ D.encode) (hRealize.comp D.measurable_encode)
  rwa [actual_wp_degree_one_raw_law D realize hRealize]

/-- N.1/O.2 success is only required almost everywhere in the original
old WP law. The excluded events still have exactly the original
normalization on the actual selected positive boundary fibre. -/
theorem actual_opened_cap_child_fibre_bad_probability_of_degree_one_chart_ae :
    ∃ C : ℝ, 0 < C ∧
    ∀ (g n N : ℕ), 2 ≤ N → ∀ (B : SourceBundle A hc)
    (hs : WP.Stable 0 (N+2)) (W : ClassicalWPTypeSource B 0 (N+2) hs)
    (F : ClassicalFiniteGeometrySource) (D : ClassicalFiniteWPDictionary B N hs W F)
    (o : OriginalCapOrbit T (g:=g) (n:=n) (k:=N+1)) (x : PositiveLengths 1),
    ∀ (realize : FiniteTree × Equiv.Perm (Fin N) → OriginalCapFibre T o x), Measurable realize →
    let S := T.cut o.val
    let c := originalCapOrbitChild T o
    let ν := G.wpMeasure (S.genus c) (S.boundaryCount c) (S.boundaryLengths x.val c)
    labelledChartConstant N • Measure.map realize (labelledCellSum N) ≤ ν →
    ∀ (oldBad : Set (G.Moduli 0 (N+2) (fun _ => 0))) (bad : Set (OriginalCapFibre T o x)),
    MeasurableSet bad → ∀ (p h : ℝ), 0 ≤ p → 2 ≤ h →
    wpProbability G 0 (N+2) oldBad ≤ ENNReal.ofReal p →
    (∀ᵐ X ∂wpProbability G 0 (N+2), (realize ∘ D.encode) X ∈ bad →
      X ∈ oldBad ∪ {X | h < originalWPNormalizedTileHeight D X}) →
    (ν univ)⁻¹ * ν bad ≤ ENNReal.ofReal (p+C/h^2+(x.val 0)^2/16) := by
  obtain ⟨C,hC,hBound⟩ := actual_opened_cap_child_fibre_bad_probability_of_degree_one_chart T
  refine ⟨C,hC,?_⟩
  intro g n N hN B hs W F D o x realize hm
  dsimp only
  intro hDom oldBad bad hBad p h hp hh hOld hOpen
  let tall := {X | h < originalWPNormalizedTileHeight D X}
  let μ := wpProbability G 0 (N+2)
  let missed := {X | (realize ∘ D.encode) X ∈ bad ∧ X ∉ oldBad ∪ tall}
  have hMiss : μ missed = 0 := by
    apply measure_mono_null ?_ (ae_iff.mp hOpen)
    exact fun X hX impliesGood => hX.2 (impliesGood hX.1)
  have hOld' : μ (oldBad ∪ missed) ≤ ENNReal.ofReal p :=
    (measure_union_le _ _).trans (by rw [hMiss,add_zero]; exact hOld)
  have hPre : (realize ∘ D.encode) ⁻¹' bad ⊆ (oldBad ∪ missed) ∪ tall := by
    intro X hX
    by_cases good : X ∈ oldBad ∪ tall
    · exact good.elim (fun hx => .inl (.inl hx)) .inr
    · exact .inl (.inr ⟨hX,good⟩)
  exact hBound g n N hN B hs W F D o x realize hm hDom
    (oldBad ∪ missed) bad hBad p h hp hh hOld' hPre

/-- Exact conditional bad probability on the true one-waist cut
target in P.3. The outsider mass is its own quadratic WP volume
defect. No equality to a reordered boundary measure is an input. -/
theorem actual_opened_cap_child_fibre_bad_probability :
    ∃ C : ℝ, 0 < C ∧
    ∀ (g n N : ℕ), 2 ≤ N → ∀ (B : SourceBundle A hc)
    (hs : WP.Stable 0 (N+2)) (W : ClassicalWPTypeSource B 0 (N+2) hs)
    (F : ClassicalFiniteGeometrySource) (D : ClassicalFiniteWPDictionary B N hs W F)
    (o : OriginalCapOrbit T (g:=g) (n:=n) (k:=N+1)) (x : PositiveLengths 1),
    ∀ (realize : PositiveOpeningCode N → OriginalCapFibre T o x), Measurable realize →
    let S := T.cut o.val
    let c := originalCapOrbitChild T o
    let ν := G.wpMeasure (S.genus c) (S.boundaryCount c) (S.boundaryLengths x.val c)
    Measure.map realize (positiveOpeningMeasure N (x.val 0)) = ν →
    ∀ (oldBad : Set (G.Moduli 0 (N+2) (fun _ => 0))) (bad : Set (OriginalCapFibre T o x)),
    MeasurableSet bad → ∀ (p h : ℝ), 0 ≤ p → 2 ≤ h →
    wpProbability G 0 (N+2) oldBad ≤ ENNReal.ofReal p →
    (openActualWPCusp D realize) ⁻¹' bad ⊆
      oldBad ∪ {X | h < originalWPNormalizedTileHeight D X} →
    (ν univ)⁻¹ * ν bad ≤ ENNReal.ofReal (p+C/h^2+(x.val 0)^2/16) := by
  obtain ⟨C,hC,hBound⟩ := actual_opened_cap_child_fibre_bad_probability_of_dominated T
  refine ⟨C,hC,?_⟩
  intro g n N hN B hs W F D o x realize hRealize
  dsimp only
  intro hPositive
  apply hBound g n N hN B hs W F D o x (openActualWPCusp D realize)
    (open_actual_wp_cusp_measurable D realize hRealize)
  exact actual_wp_opening_raw_dominated_of_positive_chart D realize hRealize _ hPositive

end WP.V5.DenseCapCount
