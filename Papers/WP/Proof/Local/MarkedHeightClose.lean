import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalContourWeakLimit

/-! Keep the sup distance estimate in the physical visit transfer for joint tests.
This uses the visit comparison in BCActualPhysicalContourHeightWeakTransfer. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry
local instance : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
local instance : BorelSpace C(I, ℝ) := ⟨rfl⟩

theorem height_close_of_visit_end
    (μ : ℕ → ProbabilityMeasure FiniteTree) (size : ℕ → ℕ)
    (hSize : Tendsto size atTop atTop)
    (hExact : ∀ n, ∀ᵐ t ∂(μ n).toMeasure, t.1.numLeaves = size n)
    (A : ℕ → FiniteTree → C(I, ℝ))
    (hA : ∀ n, AEMeasurable (A n) (μ n).toMeasure)
    (Q : ProbabilityMeasure C(I, ℝ))
    (hWeak : Tendsto (fun n => (μ n).map (A n)) atTop (𝓝 Q))
    (u : ∀ (_n : ℕ) (t : FiniteTree), Fin (finiteContourEdgeVisits t).length → I)
    (hEnd : ∀ ε η : ℝ, 0 < ε → 0 < η → ∀ᶠ n in atTop, (μ n).toMeasure.real
      {t | ∃ i, ε ≤ dist (finiteNormalizedContourHeight t (physicalVisitEndTime t i))
        (A n t (u n t i))} < η)
    (hClock : ∀ ε η : ℝ, 0 < ε → 0 < η → ∀ᶠ n in atTop, (μ n).toMeasure.real
      {t | ∃ i, ε ≤ dist (physicalVisitEndTime t i) (u n t i)} < η) :
    ∀ ε η : ℝ, 0 < ε → 0 < η → ∀ᶠ n in atTop, (μ n).toMeasure.real
      {t | ε ≤ dist (finiteNormalizedContourHeight t) (A n t)} < η := by
  let Y (_ : ℕ) : FiniteTree → C(I, ℝ) := finiteNormalizedContourHeight
  have hL : Tendsto (fun n => ((4 * size n - 2 : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop.comp hSize)
    filter_upwards [hSize.eventually (eventually_gt_atTop (0 : ℕ))] with n hn
    change (size n : ℝ) ≤ ((4 * size n - 2 : ℕ) : ℝ)
    exact_mod_cast (show size n ≤ 4 * size n - 2 by omega)
  have hMesh := tendsto_inv_atTop_zero.comp hL
  have hStep := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hSize)))
  have hClose (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
      ∀ᶠ n in atTop, (μ n).toMeasure.real {t | ε ≤ dist (Y n t) (A n t)} < η := by
    obtain ⟨δ, hδ, hOsc⟩ := weak_contour_uniform_modulus _ Q hWeak (ε / 4) (η / 4)
      (by positivity) (by positivity)
    let V : Set C(I, ℝ) := {f | ∃ s t : I, dist s t ≤ δ ∧ ε / 4 ≤ dist (f s) (f t)}
    filter_upwards [hOsc, hEnd (ε / 4) (η / 4) (by positivity) (by positivity),
      hClock (δ / 3) (η / 4) (by positivity) (by positivity),
      (tendsto_order.mp hMesh).2 (δ / 3) (by positivity),
      (tendsto_order.mp hStep).2 (ε / 4) (by positivity)] with n hObs hE hC hM hJ
    change (Real.sqrt ((size n : ℝ) + 1))⁻¹ < ε / 4 at hJ
    let M := (μ n).toMeasure
    let X : Set FiniteTree := {t | ∃ i, ε / 4 ≤ dist
      (finiteNormalizedContourHeight t (physicalVisitEndTime t i)) (A n t (u n t i))}
    let T : Set FiniteTree := {t | ∃ i, δ / 3 ≤ dist (physicalVisitEndTime t i) (u n t i)}
    let B := A n ⁻¹' V
    let S : Set FiniteTree := {t | t.1.numLeaves ≠ size n}
    have hS : M.real S = 0 := by rw [measureReal_def, ae_iff.mp (hExact n), ENNReal.toReal_zero]
    have hB : M.real B < η / 4 := by
      apply lt_of_le_of_lt _ hObs
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      exact Measure.le_map_apply (hA n) V
    have hIncl : {t | ε ≤ dist (Y n t) (A n t)} ⊆ (X ∪ T) ∪ (B ∪ S) := by
      intro t ht
      by_contra h
      simp only [mem_union, not_or] at h
      have hSize : t.1.numLeaves = size n := by simpa [S] using h.2.2
      have hEnv : ∀ s : I, dist (Y n t s) (A n t s) ≤ 3 * ε / 4 := by
        intro s
        obtain ⟨i, hi, hHeight⟩ := finiteNormalizedContourHeight_near_physicalVisitEnd t s
        have hEndClock : dist (physicalVisitEndTime t i) (u n t i) < δ / 3 :=
          lt_of_not_ge fun h' => h.1.2 ⟨i, h'⟩
        have hEndHeight : dist (Y n t (physicalVisitEndTime t i)) (A n t (u n t i)) < ε / 4 :=
          lt_of_not_ge fun h' => h.1.1 ⟨i, h'⟩
        rw [finiteContourEdgeVisits_length, hSize] at hi
        rw [hSize] at hHeight
        have hTime : dist (u n t i) s ≤ δ := by
          have hTi := dist_triangle s (physicalVisitEndTime t i) (u n t i)
          rw [dist_comm (u n t i) s]
          change ((4 * size n - 2 : ℕ) : ℝ)⁻¹ < δ / 3 at hM
          linarith
        have hOscHeight : dist (A n t (u n t i)) (A n t s) < ε / 4 :=
          lt_of_not_ge fun h' => h.2.1 ⟨u n t i, s, hTime, h'⟩
        change dist (Y n t s) (Y n t (physicalVisitEndTime t i)) ≤ _ at hHeight
        have hTri := dist_triangle (Y n t s) (Y n t (physicalVisitEndTime t i)) (A n t s)
        have hTri' := dist_triangle (Y n t (physicalVisitEndTime t i)) (A n t (u n t i)) (A n t s)
        linarith
      have hdist := (ContinuousMap.dist_le (show 0 ≤ 3 * ε / 4 by positivity)).mpr hEnv
      exact (not_le_of_gt (lt_of_le_of_lt hdist (by linarith))) ht
    have hb₁ := measureReal_union_le (μ := M) X T
    have hb₂ := measureReal_union_le (μ := M) B S
    have hb₃ := measureReal_union_le (μ := M) (X ∪ T) (B ∪ S)
    have hb₄ := measureReal_mono (μ := M) hIncl
    change M.real X < η / 4 at hE
    change M.real T < η / 4 at hC
    linarith
  exact hClose

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
