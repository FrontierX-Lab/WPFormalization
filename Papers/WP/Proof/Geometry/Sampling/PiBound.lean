import Papers.WP.Proof.Geometry.PointedProbabilityDefinitions
import Mathlib.MeasureTheory.Integral.Pi

/-! Comparison of actual marked distance matrices in a common metric space. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
namespace WP.V5.MeasuredGeometry.Sampling

variable {V : Type} [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
  [SecondCountableTopology V]

abbrev sample (μ : Measure V) (k : ℕ) := Measure.pi (fun _ : Fin k => μ)

omit [BorelSpace V] in
private lemma split {μ : Measure V} [IsProbabilityMeasure μ] {k : ℕ}
    {s : Set (Fin (k + 1) → V)} (hs : MeasurableSet s) :
    sample μ (k + 1) s = (μ.prod (sample μ k))
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => V) 0).symm ⁻¹' s) :=
  ((measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) 0).symm.measure_preimage
    hs.nullMeasurableSet).symm

omit [BorelSpace V] [SecondCountableTopology V] in
private lemma prepend_close {k : ℕ} {x y : V} {u v : Fin k → V} {r : ℝ}
    (hx : dist x y < r) (hu : dist u v < r) :
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => V) 0).symm
    dist (e (x, u)) (e (y, v)) < r := by
  have hr := dist_nonneg.trans_lt hx
  intro e
  apply (dist_pi_lt_iff hr).mpr
  intro i
  cases i using Fin.cases with
  | zero => simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply] using hx
  | succ i =>
    simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply] using (dist_pi_lt_iff hr).mp hu i

theorem sample_bound (μ ν : Measure V) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r : ℝ} (hr : 0 < r) (h : levyProkhorovDist μ ν < r) (k : ℕ)
    (s : Set (Fin k → V)) (hs : MeasurableSet s) :
    sample μ k s ≤ sample ν k (thickening (((k : ℝ) + 1) * r) s) +
      ENNReal.ofReal ((k : ℝ) * r) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_mul, zero_mul, ENNReal.ofReal_zero, add_zero]
    rcases s.eq_empty_or_nonempty with he | ⟨x, hx⟩
    · simp [he]
    have ht : thickening r s = univ := by
      refine eq_univ_of_forall fun y => mem_thickening_iff.mpr ⟨x, hx, ?_⟩
      rwa [Subsingleton.elim y x, dist_self]
    rw [ht, measure_univ]
    exact prob_le_one
  | succ k ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => V) 0).symm
    let t := thickening r s
    have ht : MeasurableSet t := isOpen_thickening.measurableSet
    let d := ((k : ℝ) + 1) * r
    have hd : 0 < d := by unfold d; positivity
    have h₁ : sample μ (k + 1) s ≤
        (ν.prod (sample μ k)) (e ⁻¹' t) + ENNReal.ofReal r := by
      rw [split hs, Measure.prod_apply_symm (e.measurable hs),
        Measure.prod_apply_symm (e.measurable ht)]
      have he := (ENNReal.lt_ofReal_iff_toReal_lt (levyProkhorovEDist_ne_top μ ν)).mpr h
      suffices ∀ u : Fin k → V, μ ((fun x => (x, u)) ⁻¹' e ⁻¹' s) ≤
          ν ((fun y => (y, u)) ⁻¹' e ⁻¹' t) + ENNReal.ofReal r by
        simpa only [lintegral_add_right _ measurable_const, lintegral_const, measure_univ,
          mul_one] using lintegral_mono (μ := sample μ k) this
      intro u
      have hz := left_measure_le_of_levyProkhorovEDist_lt he
        ((measurable_id.prodMk (measurable_const (a := u))) (e.measurable hs))
      rw [ENNReal.toReal_ofReal hr.le] at hz
      refine hz.trans (add_le_add (measure_mono ?_) le_rfl)
      intro y hy
      obtain ⟨x, hx, hyx⟩ := mem_thickening_iff.mp hy
      exact mem_thickening_iff.mpr ⟨e (x, u), hx, prepend_close hyx (by rwa [dist_self])⟩
    have h₂ : (ν.prod (sample μ k)) (e ⁻¹' t) ≤
        sample ν (k + 1) (thickening d t) + ENNReal.ofReal ((k : ℝ) * r) := by
      have hb : MeasurableSet (thickening d t) := isOpen_thickening.measurableSet
      rw [split hb, Measure.prod_apply (e.measurable ht), Measure.prod_apply (e.measurable hb)]
      suffices ∀ x : V, sample μ k (Prod.mk x ⁻¹' e ⁻¹' t) ≤
          sample ν k (Prod.mk x ⁻¹' e ⁻¹' thickening d t) + ENNReal.ofReal ((k : ℝ) * r) by
        simpa only [lintegral_add_right _ measurable_const, lintegral_const, measure_univ,
          mul_one] using lintegral_mono (μ := ν) this
      intro x
      refine (ih _ ((measurable_const.prodMk measurable_id) (e.measurable ht))).trans
        (add_le_add (measure_mono ?_) le_rfl)
      intro v hv
      obtain ⟨u, hu, hvu⟩ := mem_thickening_iff.mp hv
      exact mem_thickening_iff.mpr ⟨e (x, u), hu, prepend_close (by rwa [dist_self]) hvu⟩
    have he : ((↑(k + 1) : ℝ) + 1) * r = d + r := by unfold d; push_cast; ring
    rw [he, Nat.cast_succ, add_mul (k : ℝ), one_mul, ENNReal.ofReal_add (by positivity) hr.le,
      ← add_assoc]
    exact h₁.trans (add_le_add (h₂.trans (add_le_add
      (measure_mono (thickening_thickening_subset d r s)) le_rfl)) le_rfl)

end WP.V5.MeasuredGeometry.Sampling
