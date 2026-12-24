import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginIndexedFoldedJoins
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteOppositeContourLaw

/-! The original source of (75): its actual physical finite area and
the nearest of its original marked leaf times. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology UpperHalfPlane MatrixGroups ENNReal unitInterval ProbabilityTheory

namespace WP.V5.Brownian.BC
open Common WP.V5.Brownian.BC.Geometry FiniteWPAreaLaw WPQStarClassCoupling
open WP.V5.Brownian WP.V5.Brownian.Classical.ConditionalTransport
open WP.V5.Local WP.V5.Local.Representation

/-- On the exact period realized by the original directed rows, the
normalized full-area sample has the required uniform interval lower bound. -/
theorem actual_finite_origin_clock_interval_lower_of_rows (F : ClassicalFiniteGeometrySource)
    (f : StrictFiniteTree 0 → ContourCornerTag → ℝ)
    (hf : Measurable (fun p : StrictFiniteTree 0 × ContourCornerTag => f p.1 p.2))
    (hZero : ∀ t, f t none = 0)
    (hSpec : ∀ (t : StrictFiniteTree 0), 2 ≤ t.val.1.numLeaves →
      let D := (finiteContourOppositeVisits t.val).length
      let x := liftContourAbscissas (finiteOriginIndexedVisitPhase f t)
      ∃ _ : (i : Fin D) → FiniteOriginIndexedRedVisit t (F.realize t)
          (finiteOppositeVisitAt t.val i) (x i.val) (x (i.val+1)), x D = 1) :
    let time (p : StrictFiniteTree 0 × ℍ) := developedContourTime (finiteOriginIndexedContourAbscissa f p.1)
      (((finiteOriginUnitFrame p.1 (F.realize p.1))⁻¹) • finiteOriginLift F p).re
    let raw := fullAreaContourTimeKernel (finiteCofiniteGroup F) (measurable_finiteCofiniteGroup F) time
    ∀ (t : StrictFiniteTree 0) (s u : I),
      (u:ℝ)-(s:ℝ) - (16*(contourStackHeight (decode t.val.1 t.val.2):ℝ)+3)/(2*(t.val.1.numLeaves:ℝ)) ≤
        (raw t).real (Icc s u) := by
  intro time raw t s u
  by_cases hN : 2 ≤ t.val.1.numLeaves
  · obtain ⟨rows,hPeriod⟩ := hSpec t hN
    exact actual_finite_indexed_complete_strip_area_lower F t hN f hf (hZero t) hPeriod rows
      (actual_finite_indexed_turn_weight_nonneg t (F.realize t) hN _ (strictMono_liftContourAbscissas _) rows)
      (fun p i hLeaf hI hI' => (actual_finite_indexed_folded_turn_weight t (F.realize t) hN _
        (strictMono_liftContourAbscissas _) rows p i hLeaf hI hI').ge)
      (fun p ab L R i j k hTree hI hI' hJ hJ' hK hK' =>
        (actual_finite_indexed_cubic_turn_sum t (F.realize t) hN _ rows p ab L R i j k
          hTree hI hI' hJ hJ' hK hK').ge) s u
  · have hLeaves := t.val.1.numLeaves_pos
    have hOne : t.val.1.numLeaves = 1 := by omega
    have hH : (0:ℝ) ≤ contourStackHeight (decode t.val.1 t.val.2) := Nat.cast_nonneg _
    have hDiff : (u:ℝ)-(s:ℝ) ≤ 1 := by linarith only [s.2.1,u.2.2]
    have hErr : (1:ℝ) ≤ (16*(contourStackHeight (decode t.val.1 t.val.2):ℝ)+3)/(2*(t.val.1.numLeaves:ℝ)) := by
      rw [hOne,Nat.cast_one,mul_one]
      linarith only [hH]
    exact (sub_nonpos.mpr (hDiff.trans hErr)).trans ENNReal.toReal_nonneg

/-- The original normalized full-area sample puts at least the
length minus the explicit height error in each actual clock interval. -/
theorem actual_finite_origin_complete_clock_interval_lower (F : ClassicalFiniteGeometrySource) :
    ∃ f : StrictFiniteTree 0 → ContourCornerTag → ℝ,
      Measurable (fun p : StrictFiniteTree 0 × ContourCornerTag => f p.1 p.2) ∧
      (∀ t, f t none = 0) ∧
      (∀ t a, f t a ∈ Ico (0:ℝ) 1) ∧
      let time (p : StrictFiniteTree 0 × ℍ) := developedContourTime (finiteOriginIndexedContourAbscissa f p.1)
        (((finiteOriginUnitFrame p.1 (F.realize p.1))⁻¹) • finiteOriginLift F p).re
      let raw := fullAreaContourTimeKernel (finiteCofiniteGroup F) (measurable_finiteCofiniteGroup F) time
      ∀ (t : StrictFiniteTree 0) (s u : I),
        (u:ℝ)-(s:ℝ) - (16*(contourStackHeight (decode t.val.1 t.val.2):ℝ)+3)/(2*(t.val.1.numLeaves:ℝ)) ≤
          (raw t).real (Icc s u) := by
  obtain ⟨f,hf,hZero,hRange,hSpec⟩ := original_finiteOrigin_indexed_directed_red_visits F
  exact ⟨f,hf,hZero,hRange,actual_finite_origin_clock_interval_lower_of_rows F f hf hZero hSpec⟩

/-- Equation (75) on the same original finite area law, with the
physical opposite contour and the true marked leaf-time readout. -/
theorem actual_finite_origin_opposite_leafTime_weak_uniform
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (F : ClassicalFiniteGeometrySource)
    (tree : ∀ n, Ω n → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (hTreeLaw : ∀ n > 0, (P n).map (tree n) = strictFiniteBCTreeLaw n)
    {Θ : Type*} [MeasurableSpace Θ] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (coupled : ℕ → Θ → StrictFiniteTree 0) (hCoupled : ∀ n, Measurable (coupled n))
    (hCoupledLaw : ∀ n > 0, Q.map (coupled n) = strictFiniteBCTreeLaw n)
    (heightLimit : Θ → C(I,ℝ))
    (hHeight : ∀ᵐ w ∂Q, Tendsto (fun n => finiteNormalizedContourHeight (coupled n w).val)
      atTop (𝓝 (heightLimit w))) :
    ∃ f : StrictFiniteTree 0 → ContourCornerTag → ℝ,
      ∃ hf : Measurable (fun p : StrictFiniteTree 0 × ContourCornerTag => f p.1 p.2),
      (∀ t, f t none = 0) ∧
      let Γ (n : ℕ) (w : Ω n) := finiteCofiniteGroup F (tree n w)
      let hΓ (n : ℕ) := (measurable_finiteCofiniteGroup F).comp (hTree n)
      let times (n : ℕ) (w : Ω n) := actualOppositeContourLeafTimes n (tree n w)
      let time (p : StrictFiniteTree 0 × ℍ) := developedContourTime (finiteOriginIndexedContourAbscissa f p.1)
        (((finiteOriginUnitFrame p.1 (F.realize p.1))⁻¹) • finiteOriginLift F p).re
      let contourTime (n : ℕ) (w : Ω n × ℍ) := time (tree n w.1,w.2)
      let ρ (n : ℕ) := fullAreaLeafTimeKernel (Γ n) (hΓ n) (times n) (contourTime n)
      let _ : ∀ n, IsMarkovKernel (ρ n) := fun n => fullAreaLeafTimeKernel_isMarkov
        (Γ n) (hΓ n) (times n) (fun i => (measurable_actualOppositeContourLeafTimes n i).comp (hTree n))
        (contourTime n) ((measurable_finiteOriginContourTime F (finiteOriginIndexedContourAbscissa f)
          (fun t => (finiteOriginIndexedContourAbscissa_strictMono f t).monotone)
          (measurable_finiteOriginIndexedContourAbscissa hf)).comp
          (((hTree n).comp measurable_fst).prodMk measurable_snd))
      WeakInProbabilityToUniform P (fun n => (ρ n).fst) := by
  obtain ⟨f,hf,hZero,_,hInterval⟩ := actual_finite_origin_complete_clock_interval_lower F
  exact ⟨f,hf,hZero,actual_finite_opposite_leafTime_law_of_height_and_interval_lower
    P F tree hTree hTreeLaw Q coupled hCoupled hCoupledLaw heightLimit hHeight
    (finiteOriginIndexedContourAbscissa f) (finiteOriginIndexedContourAbscissa_strictMono f)
    (measurable_finiteOriginIndexedContourAbscissa hf) hInterval⟩

end WP.V5.Brownian.BC
