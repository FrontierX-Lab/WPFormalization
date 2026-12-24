import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Instances.CantorSet

/-! Encode a Polish space by a countable basis whose boundaries are null
for the specified limit law. The inverse tracks convergence on the
actual image of the coding. -/

noncomputable section
set_option autoImplicit false

open Filter Function MeasureTheory Set TopologicalSpace Metric
open scoped Topology

namespace WP.Probability.Skorokhod

private theorem exists_null_sphere_radius {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    (x : E) (a b : ℝ) (hab : a < b) :
    ∃ r ∈ Ioo a b, μ (sphere x r) = 0 := by
  have hCount : {r : ℝ | 0 < μ (sphere x r)}.Countable :=
    Measure.countable_meas_level_set_pos ((continuous_id.dist continuous_const).measurable)
  obtain ⟨r,hr,hn⟩ := (hCount.dense_compl ℝ).inter_open_nonempty _ isOpen_Ioo
    (nonempty_Ioo.mpr hab)
  exact ⟨r,hr,nonpos_iff_eq_zero.mp (not_lt.mp hn)⟩

private theorem exists_null_boundary_ball_basis {E : Type*} [MetricSpace E] [SeparableSpace E]
    [Nonempty E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasure μ] :
    ∃ U : ℕ → Set E,
      (∀ i, IsOpen (U i)) ∧
      (∀ i, μ (frontier (U i)) = 0) ∧
      ∀ x V, IsOpen V → x ∈ V → ∃ i, x ∈ U i ∧ U i ⊆ V := by
  let w (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hw (k : ℕ) : 0 < w k := by dsimp [w]; positivity
  have hRadius (i k : ℕ) : ∃ r ∈ Ioo (w k / 2) (w k),
      μ (sphere (denseSeq E i) r) = 0 :=
    exists_null_sphere_radius μ (denseSeq E i) _ _ (by linarith only [hw k])
  choose r hr hZero using hRadius
  let U (j : ℕ) := ball (denseSeq E (Nat.unpair j).1) (r (Nat.unpair j).1 (Nat.unpair j).2)
  refine ⟨U,fun _ => isOpen_ball,fun j => measure_mono_null frontier_ball_subset_sphere
    (hZero _ _),?_⟩
  intro x V hV hx
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hV x hx
  obtain ⟨k,hk⟩ := exists_nat_gt (2 / ε)
  have hDen : 0 < (k : ℝ) + 1 := by positivity
  have hk' : 2 / ε < (k : ℝ) + 1 := hk.trans (by linarith)
  have hMul := (div_lt_iff₀ hε).mp hk'
  have hSmall : w k < ε / 2 := by
    apply (div_lt_iff₀ hDen).mpr
    nlinarith only [hMul]
  obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq E) x (w k / 2) (by positivity)
  have hdist : dist x (denseSeq E i) < w k / 2 := by
    simpa only [dist_comm] using hi
  refine ⟨Nat.pair i k,?_,?_⟩
  · change x ∈ ball (denseSeq E (Nat.unpair (Nat.pair i k)).1)
      (r (Nat.unpair (Nat.pair i k)).1 (Nat.unpair (Nat.pair i k)).2)
    rw [Nat.unpair_pair]
    exact hdist.trans (hr i k).1
  · intro y hy
    apply hsub
    change y ∈ ball (denseSeq E (Nat.unpair (Nat.pair i k)).1)
      (r (Nat.unpair (Nat.pair i k)).1 (Nat.unpair (Nat.pair i k)).2) at hy
    rw [Nat.unpair_pair] at hy
    change dist y (denseSeq E i) < r i k at hy
    change dist y x < ε
    have hTriangle := dist_triangle y (denseSeq E i) x
    rw [dist_comm (denseSeq E i) x] at hTriangle
    linarith only [hTriangle,hy,(hr i k).2,hdist,hSmall,hε]

private def bits {E : Type*} (U : ℕ → Set E) (x : E) (i : ℕ) : Bool := by
  classical
  exact if x ∈ U i then true else false

private theorem continuousAt_bits {E : Type*} [TopologicalSpace E] (U : ℕ → Set E)
    (hOpen : ∀ i, IsOpen (U i)) {x : E} (hx : ∀ i, x ∉ frontier (U i)) :
    ContinuousAt (bits U) x := by
  apply continuousAt_pi.mpr
  intro i
  by_cases h : x ∈ U i
  · apply tendsto_const_nhds.congr'
    have hEv : ∀ᶠ y in 𝓝 x, y ∈ U i := (hOpen i).mem_nhds h
    filter_upwards [hEv] with y hy
    simp [bits,h,hy]
  · have hCl : x ∉ closure (U i) := fun hC =>
      hx i ⟨hC,fun hI => h (interior_subset hI)⟩
    apply tendsto_const_nhds.congr'
    have hEv : ∀ᶠ y in 𝓝 x, y ∈ (closure (U i))ᶜ :=
      isClosed_closure.isOpen_compl.mem_nhds hCl
    filter_upwards [hEv] with y hy
    have hNo : y ∉ U i := fun hy' => hy (subset_closure hy')
    simp [bits,h,hNo]

/-- The Borel code is continuous at almost every point of the stated
finite measure. Convergence of coded sequences to any coded point
implies convergence of the original sequence. -/
theorem exists_continuity_code {E : Type*} [MetricSpace E] [PolishSpace E]
    [Nonempty E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasure μ] :
    ∃ f : E → ℝ, MeasurableEmbedding f ∧
      (∀ᵐ x ∂μ, ContinuousAt f x) ∧
      ∀ (xs : ℕ → E) (x : E), Tendsto (f ∘ xs) atTop (𝓝 (f x)) → Tendsto xs atTop (𝓝 x) := by
  classical
  obtain ⟨U,hOpen,hNull,hBasis⟩ := exists_null_boundary_ball_basis μ
  let c := cantorSetHomeomorphNatToBool.symm
  let f (x : E) : ℝ := (c (bits U x)).1
  have hBitsMeas : Measurable (bits U) := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_const.piecewise (hOpen i).measurableSet measurable_const
  have hMeas : Measurable f :=
    measurable_subtype_coe.comp (c.continuous.measurable.comp hBitsMeas)
  have hInj : Injective f := by
    intro x y he
    have hEq : bits U x = bits U y := c.injective (Subtype.ext he)
    by_contra hne
    obtain ⟨i,hi,hsub⟩ := hBasis x {y}ᶜ isClosed_singleton.isOpen_compl (by simpa using hne)
    have hy : y ∉ U i := fun hy => (hsub hy) rfl
    have hh := congrFun hEq i
    simp [bits,hi,hy] at hh
  refine ⟨f,hMeas.measurableEmbedding hInj,?_,?_⟩
  · have hEvery : ∀ᵐ x ∂μ, ∀ i, x ∉ frontier (U i) := ae_all_iff.mpr fun i => by
      rw [ae_iff]
      simpa using hNull i
    filter_upwards [hEvery] with x hx
    exact continuous_subtype_val.continuousAt.comp
      (c.continuous.continuousAt.comp (continuousAt_bits U hOpen hx))
  · intro xs x h
    have hc : Tendsto (fun n => c (bits U (xs n))) atTop (𝓝 (c (bits U x))) :=
      tendsto_subtype_rng.mpr h
    have hb : Tendsto (fun n => bits U (xs n)) atTop (𝓝 (bits U x)) := by
      have hh := (c.symm.continuous.tendsto (c (bits U x))).comp hc
      simpa only [Function.comp_def,Homeomorph.symm_apply_apply] using hh
    apply _root_.tendsto_nhds.mpr
    intro V hV hx
    obtain ⟨i,hi,hsub⟩ := hBasis x V hV hx
    have hM : ({true} : Set Bool) ∈ 𝓝 (bits U x i) :=
      (isOpen_discrete _).mem_nhds (by simp [bits,hi])
    filter_upwards [((tendsto_pi_nhds.mp hb) i).eventually hM] with n hn
    apply hsub
    by_contra h
    change bits U (xs n) i ∈ ({true} : Set Bool) at hn
    simp [bits,h] at hn

end WP.Probability.Skorokhod
