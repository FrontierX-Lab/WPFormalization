import Papers.WP.Proof.Geometry.MeasuredScaling.ScaleProper
import Papers.WP.Proof.Geometry.CompactProperEndpoint.MetricTopology
import Mathlib.Topology.MetricSpace.Gluing

/-! Quantitative rooted GHP control for changed distance and mass normalizations
on one fixed compact carrier. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace WP.V5.MeasuredGeometry

/-- Scale the whole compact carrier, preserving its root and keeping all the
original geometry. The measure is multiplied by a finite nonnegative factor. -/
def scaleCompact (X : CompactPointedMeasured) (a : ℝ) (ha : 0 < a) (b : ℝ≥0) :
    CompactPointedMeasured :=
  ⟨(scaleProper a ha b X.toProper).toPointedMeasured, X.compact, by
    change IsFiniteMeasure (b • X.measure)
    infer_instance⟩

private theorem scaled_measure_mass_error (X : CompactPointedMeasured) (b c : ℝ≥0)
    {S T : Set X} (hST : S ⊆ T) :
    (b : ℝ≥0∞) * X.measure S ≤
      (c : ℝ≥0∞) * X.measure T + ENNReal.ofReal (|(b : ℝ) - c| * X.measure.real univ) := by
  have hbs : (b : ℝ≥0∞) * X.measure S ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  have hct : (c : ℝ≥0∞) * X.measure T ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  apply (ENNReal.toReal_le_toReal hbs (ENNReal.add_ne_top.mpr ⟨hct, ENNReal.ofReal_ne_top⟩)).mp
  rw [ENNReal.toReal_add hct ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, ENNReal.coe_toReal, ENNReal.toReal_ofReal (by positivity)]
  have hST' := ENNReal.toReal_mono (measure_ne_top X.measure T) (measure_mono hST)
  have hS' := ENNReal.toReal_mono (measure_ne_top X.measure univ)
    (measure_mono (subset_univ S))
  calc
    _ = (c : ℝ) * (X.measure S).toReal + ((b : ℝ) - c) * (X.measure S).toReal := by ring
    _ ≤ (c : ℝ) * (X.measure T).toReal + |(b : ℝ) - c| * X.measure.real univ :=
      add_le_add (mul_le_mul_of_nonneg_left hST' c.coe_nonneg)
        ((mul_le_mul_of_nonneg_right (le_abs_self _) ENNReal.toReal_nonneg).trans
          (mul_le_mul_of_nonneg_left hS' (abs_nonneg _)))

private theorem compact_ghp_scaled_le
    (X : CompactPointedMeasured) (a d : ℝ) (ha : 0 < a) (hd : 0 < d)
    (b c : ℝ≥0) (δ : ℝ) (hδ : 0 < δ)
    (hDist : |a - d| * diam (univ : Set X) ≤ 2 * δ) :
    compactGHP (scaleCompact X a ha b).toPointedMeasured (scaleCompact X d hd c).toPointedMeasured
      ≤ 3 * δ + |(b : ℝ) - c| * X.measure.real univ := by
  let U := scaleCompact X a ha b
  let V := scaleCompact X d hd c
  let f : X → U := id
  let g : X → V := id
  let : Nonempty X := ⟨X.root⟩
  have hfg (x y : X) : |dist (f x) (f y) - dist (g x) (g y)| ≤ 2 * δ := by
    change |a * dist x y - d * dist x y| ≤ 2 * δ
    rw [← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]
    exact (mul_le_mul_of_nonneg_left (dist_le_diam_of_mem isCompact_univ.isBounded
      (mem_univ x) (mem_univ y)) (abs_nonneg _)).trans hDist
  let m := glueMetricApprox f g δ hδ hfg
  let : MetricSpace (U ⊕ V) := m
  let : MeasurableSpace (U ⊕ V) := borel (U ⊕ V)
  let : BorelSpace (U ⊕ V) := ⟨rfl⟩
  let l : U → U ⊕ V := Sum.inl
  let r : V → U ⊕ V := Sum.inr
  have hl : Isometry l := Isometry.of_dist_eq (fun x y => glueDist.eq_1 f g δ x y)
  have hr : Isometry r := Isometry.of_dist_eq (fun x y => glueDist.eq_2 f g δ x y)
  have hCross (x : X) : dist (l (f x)) (r (g x)) = δ := glueDist_glued_points f g δ x
  have hRoot : dist (l U.root) (r V.root) = δ := hCross X.root
  have hHausdorff : hausdorffDist (range l) (range r) ≤ δ := by
    apply hausdorffDist_le_of_mem_dist hδ.le
    · rintro _ ⟨x, rfl⟩
      refine ⟨r (g x), mem_range_self _, ?_⟩
      exact (hCross x).le
    · rintro _ ⟨x, rfl⟩
      refine ⟨l (f x), mem_range_self _, ?_⟩
      rw [dist_comm]
      exact (hCross x).le
  let E := |(b : ℝ) - c| * X.measure.real univ
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hLP : levyProkhorovDist (U.measure.map l) (V.measure.map r) ≤ δ + E := by
    apply ENNReal.toReal_le_of_le_ofReal (add_nonneg hδ.le hE)
    apply levyProkhorovEDist_le_of_forall
    intro ε S hε hεtop hS
    have hεpos := ENNReal.toReal_pos hε.bot_lt.ne' hεtop.ne
    have ht : δ + E < ε.toReal := by
      exact (ENNReal.ofReal_lt_ofReal_iff hεpos).mp
        (by simpa only [ENNReal.ofReal_toReal hεtop.ne] using hε)
    have hδt : δ < ε.toReal := by linarith
    have hEt : ENNReal.ofReal E ≤ ε :=
      (ENNReal.ofReal_le_ofReal (by linarith)).trans_eq (ENNReal.ofReal_toReal hεtop.ne)
    rw [Measure.map_apply hl.continuous.measurable hS,
      Measure.map_apply hr.continuous.measurable hS,
      Measure.map_apply hl.continuous.measurable isOpen_thickening.measurableSet,
      Measure.map_apply hr.continuous.measurable isOpen_thickening.measurableSet]
    refine ⟨?_, ?_⟩
    · have hSub : (fun x : X => l (f x)) ⁻¹' S ⊆
          (fun x : X => r (g x)) ⁻¹' thickening ε.toReal S := by
        intro x hx
        exact mem_thickening_iff.mpr ⟨l (f x), hx, by rw [dist_comm, hCross]; exact hδt⟩
      change ((b : ℝ≥0∞) • X.measure) _ ≤ ((c : ℝ≥0∞) • X.measure) _ + ε
      simp only [Measure.smul_apply, smul_eq_mul]
      exact (scaled_measure_mass_error X b c hSub).trans (add_le_add_right hEt _)
    · have hSub : (fun x : X => r (g x)) ⁻¹' S ⊆
          (fun x : X => l (f x)) ⁻¹' thickening ε.toReal S := by
        intro x hx
        exact mem_thickening_iff.mpr ⟨r (g x), hx, by rw [hCross]; exact hδt⟩
      change ((c : ℝ≥0∞) • X.measure) _ ≤ ((b : ℝ≥0∞) • X.measure) _ + ε
      simp only [Measure.smul_apply, smul_eq_mul]
      have he := scaled_measure_mass_error X c b hSub
      rw [abs_sub_comm] at he
      exact he.trans (add_le_add_right hEt _)
  have hCost : compactGHP U.toPointedMeasured V.toPointedMeasured ≤
      commonAmbientGHPCost U.toPointedMeasured V.toPointedMeasured m := by
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨m', _, rfl⟩
      exact add_nonneg (add_nonneg dist_nonneg hausdorffDist_nonneg) ENNReal.toReal_nonneg
    · exact ⟨m, ⟨hl, hr⟩, rfl⟩
  refine hCost.trans ?_
  change dist (l U.root) (r V.root) + hausdorffDist (range l) (range r) +
      levyProkhorovDist (U.measure.map l) (V.measure.map r) ≤ 3 * δ + E
  rw [hRoot]
  linarith only [hHausdorff, hLP]

/-- The actual GHP distance on the whole compact carrier is controlled by
its diameter and total mass under simultaneous distance and mass rescaling. -/
theorem compact_ghp_rescaling_le
    (X : CompactPointedMeasured) (a d : ℝ) (ha : 0 < a) (hd : 0 < d) (b c : ℝ≥0) :
    compactGHP (scaleCompact X a ha b).toPointedMeasured (scaleCompact X d hd c).toPointedMeasured ≤
      (3 / 2 : ℝ) * |a - d| * diam (univ : Set X) + |(b : ℝ) - c| * X.measure.real univ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := |a - d| * diam (univ : Set X) / 2 + ε / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hDist : |a - d| * diam (univ : Set X) ≤ 2 * δ := by dsimp [δ]; linarith
  exact (compact_ghp_scaled_le X a d ha hd b c δ hδ hDist).trans_eq (by dsimp [δ]; ring)

/-- Joint continuity in the two scaling factors for the same measured carrier. -/
theorem compact_ghp_rescaling_tendsto {ι : Type*} (F : Filter ι)
    (X : CompactPointedMeasured) (a : ι → ℝ) (ha : ∀ i, 0 < a i)
    (b : ι → ℝ≥0) (d : ℝ) (hd : 0 < d) (c : ℝ≥0)
    (hA : Tendsto a F (𝓝 d)) (hB : Tendsto b F (𝓝 c)) :
    let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
    Tendsto (fun i => toCompactGHP (scaleCompact X (a i) (ha i) (b i))) F
      (𝓝 (toCompactGHP (scaleCompact X d hd c))) := by
  let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hB' : Tendsto (fun i => (b i : ℝ)) F (𝓝 (c : ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hB
  have hA₀ : Tendsto (fun i => |a i - d|) F (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (hA.sub_const d).abs
  have hB₀ : Tendsto (fun i => |(b i : ℝ) - c|) F (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (hB'.sub_const (c : ℝ)).abs
  have hUpper := (((hA₀.const_mul (3 / 2 : ℝ)).mul_const (diam (univ : Set X))).add
    (hB₀.mul_const (X.measure.real univ)))
  simp only [mul_zero, zero_mul, add_zero] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
    (fun _ => dist_nonneg) fun i => ?_
  change compactGHPDistance (toCompactGHP (scaleCompact X (a i) (ha i) (b i)))
    (toCompactGHP (scaleCompact X d hd c)) ≤ _
  have eq :
      compactGHPDistance (toCompactGHP (scaleCompact X (a i) (ha i) (b i)))
        (toCompactGHP (scaleCompact X d hd c)) =
      compactGHP (scaleCompact X (a i) (ha i) (b i)).toPointedMeasured
        (scaleCompact X d hd c).toPointedMeasured :=
    CompactGHPQuotient.representative_inf_eq _ _
  rw [eq]
  exact compact_ghp_rescaling_le X (a i) d (ha i) hd (b i) c

end WP.V5.MeasuredGeometry
