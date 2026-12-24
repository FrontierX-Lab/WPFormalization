import Papers.WP.Proof.Spectral.Joint.MeasurableCorePeriodGram
import Papers.WP.Proof.Spectral.Cusps.CuspBandValue

/-! Borel horocycle band integrals of the periodized plane tests. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Task2.CriticalMoving.Joint.TestPlane

open WP.Geometry.HyperbolicModel WP.V5.Local WP.V5.Local.Representation

private theorem point_measurable :
    Measurable (fun p : ℝ × {y : ℝ // 0 < y} => Cusps.upperPoint p.1 p.2) := by
  apply Continuous.measurable
  apply UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr
  change Continuous (fun p : ℝ × {y : ℝ // 0 < y} => (p.1 : ℂ) + (p.2.val : ℂ) * Complex.I)
  fun_prop

variable {Ω : Type*} [MeasurableSpace Ω] {group : Ω → SurfaceGroup}

private theorem measurable_strip (h : Measurable group) (f : C(ℂ, ℂ))
    (c : Ω → PSL2) (hc : Measurable c) :
    Measurable (fun p : (Ω × ℝ) × ℝ => if hy : 0 < p.1.2 then
      read f (group p.1.1, c p.1.1 • Cusps.upperPoint p.2 ⟨p.1.2, hy⟩) else 0) := by
  let y (t : ℝ) : {s : ℝ // 0 < s} := ⟨if 0 < t then t else 1,
    by split <;> first | assumption | exact zero_lt_one⟩
  have hy : Measurable y :=
    (Measurable.ite measurableSet_Ioi measurable_id measurable_const).subtype_mk
  have hz : Measurable (fun p : (Ω × ℝ) × ℝ => Cusps.upperPoint p.2 (y p.1.2)) :=
    point_measurable.comp (measurable_snd.prodMk (hy.comp measurable_fst.snd))
  have ha := (continuous_smul : Continuous (fun q : PSL2 × ℍ => q.1 • q.2)).measurable.comp
    ((hc.comp measurable_fst.fst).prodMk hz)
  have ht := (measurable_read f).comp ((h.comp measurable_fst.fst).prodMk ha)
  convert Measurable.ite (measurableSet_lt (measurable_const (a := (0 : ℝ)))
    measurable_fst.snd) ht
    (measurable_const (a := (0 : ℂ))) using 1
  · funext p
    by_cases hp : 0 < p.1.2 <;> simp [y, hp]
  · exact fun _ => inferInstance

/-- Integration is on the literal band in the chosen projective frame.
No measurable choice of a lift of that frame is involved. -/
theorem measurable_period_band (h : Measurable group)
    (l : ∀ x, SL2Lift (Deck (group x))) [∀ x, DiscreteTopology (l x).group]
    (f : C(ℂ, ℂ)) {N : ℕ} (hf : Bounded N f) (c : Ω → PSL2) (hc : Measurable c) :
    Measurable (fun x => Cusps.cuspBandValue (l x).group (c x) (period (l x).group f)) := by
  have h₁ := StronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Icc 0 1)) (measurable_strip h f c hc).stronglyMeasurable
  have h₂ := StronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Icc 1 2)) h₁
  convert h₂.measurable using 1
  funext x
  unfold Cusps.cuspBandValue
  simp_rw [read_period (group x) (l x) f hf]

end WP.V5.Task2.CriticalMoving.Joint.TestPlane
