import Papers.WP.Proof.Local.BrownianCompactTest
import Mathlib.MeasureTheory.Integral.Prod

/-! The deterministic-time integral identity from the original martingale
problem, and the adapted events used for localization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal Topology ContDiff Manifold

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ]

local notation "Q" => OrbitSurface Γ
local notation "Ω" => NativeBrownianPath Γ

local instance : MeasurableSpace Ω := borel Ω
local instance : BorelSpace Ω := ⟨rfl⟩

namespace BrownianEstimates

def occupation (g : Q → ℝ) (s t : ℝ≥0) (w : Ω) : ℝ :=
  ∫ r in (s : ℝ)..(t : ℝ), g (w r.toNNReal)

omit [DiscreteTopology Γ] in
theorem occ_interval {g : Q → ℝ} (hg : Continuous g) (a b : ℝ) (w : Ω) :
    IntervalIntegrable (fun r : ℝ => g (w r.toNNReal)) volume a b :=
  (hg.comp (w.continuous.comp (show Continuous Real.toNNReal by fun_prop))).intervalIntegrable a b

omit [DiscreteTopology Γ] in
theorem occ_add {g : Q → ℝ} (hg : Continuous g) (s a b : ℝ≥0) (w : Ω) :
    occupation g s a w + occupation g a b w = occupation g s b w :=
  intervalIntegral.integral_add_adjacent_intervals
    (occ_interval hg _ _ w) (occ_interval hg _ _ w)

omit [DiscreteTopology Γ] in
theorem occ_nonneg {g : Q → ℝ} (h0 : ∀ q, 0 ≤ g q) {a b : ℝ≥0} (hab : a ≤ b) (w : Ω) :
    0 ≤ occupation g a b w :=
  intervalIntegral.integral_nonneg (show (a : ℝ) ≤ b from hab) (fun _ _ => h0 _)


omit [DiscreteTopology Γ] in
theorem eval_int (ν : Measure Ω) [IsFiniteMeasure ν]
    {g : Q → ℝ} (hg : Continuous g) (hb : ∃ C, ∀ x, ‖g x‖ ≤ C)
    (t : ℝ≥0) : Integrable (fun w : Ω => g (w t)) ν := by
  obtain ⟨C, hC⟩ := hb
  refine Integrable.mono' (integrable_const (μ := ν) C) ?_ (Eventually.of_forall fun _ => hC _)
  exact (hg.comp (continuous_eval_const t)).aestronglyMeasurable

theorem obs_int (ν : Measure Ω) [IsFiniteMeasure ν]
    {g : Q → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) (a b : ℝ≥0) :
    Integrable (fun p : Ω × ℝ => g (p.1 p.2.toNNReal))
      (ν.prod (volume.restrict (Ioc (a : ℝ) b))) := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hg
  have hc : Continuous (fun p : Ω × ℝ => g (p.1 p.2.toNNReal)) :=
    hg.comp (continuous_fst.eval ((show Continuous Real.toNNReal by fun_prop).comp continuous_snd))
  refine Integrable.mono' (integrable_const
    (μ := ν.prod (volume.restrict (Ioc (a : ℝ) b))) C) ?_ (Eventually.of_forall fun _ => hC _)
  exact hc.aestronglyMeasurable

theorem occ_int (ν : Measure Ω) [IsFiniteMeasure ν]
    {g : Q → ℝ} (hg : Continuous g) (hs : HasCompactSupport g)
    {a b : ℝ≥0} (hab : a ≤ b) : Integrable (occupation g a b) ν := by
  unfold occupation
  simp_rw [intervalIntegral.integral_of_le (show (a : ℝ) ≤ b from hab)]
  exact (obs_int ν hg hs a b).integral_prod_left

theorem eval_measurable (a : ℝ≥0) :
    Measurable[nativeBrownianFiltration Γ a] (fun w : Ω => w a) := by
  have h : StronglyAdapted (nativeBrownianFiltration Γ) (fun t (w : Ω) => w t) :=
    Filtration.stronglyAdapted_natural (fun t =>
      (continuous_eval_const t).measurable.stronglyMeasurable)
  exact (h a).measurable

theorem measurable_history {K : Set Q} (hK : IsClosed K) (u : ℝ≥0) :
    MeasurableSet[nativeBrownianFiltration Γ u] {w : Ω | ∀ r ≤ u, w r ∈ K} := by
  obtain ⟨d, hd, he⟩ := TopologicalSpace.exists_countable_dense (Iic u)
  have : Countable d := hd.to_subtype
  have hEq : {w : Ω | ∀ r ≤ u, w r ∈ K} =
      ⋂ i : d, {w : Ω | w i.val.val ∈ K} := by
    ext w
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h i => h _ i.val.property, ?_⟩
    intro h r hr
    have hsub : d ⊆ (fun t : Iic u => w t.val) ⁻¹' K :=
      fun t ht => h ⟨t, ht⟩
    exact closure_minimal hsub (hK.preimage (w.continuous.comp continuous_subtype_val))
      (he ⟨r, hr⟩)
  rw [hEq]
  refine MeasurableSet.iInter fun i => ?_
  exact (nativeBrownianFiltration Γ).mono i.val.property _
    ((eval_measurable i.val.val) hK.measurableSet)

theorem dynkin [IsCancelSMul Γ ℍ] (B : NativeBrownianLaw Γ) (o : Q)
    (v : Q → ℝ) (hv : Continuous v)
    (hs : HasCompactSupport v)
    (hd : ∀ z : ℍ, ContDiffAt ℝ 2 (realComplexLift Γ v) (z : ℂ))
    {a b : ℝ≥0} (hab : a ≤ b) {A : Set Ω}
    (hA : MeasurableSet[nativeBrownianFiltration Γ a] A) :
    (∫ w in A, v (w b) ∂B.paths o) - (∫ w in A, v (w a) ∂B.paths o) =
      ∫ w in A, occupation (nativeBrownianGenerator Γ v hd) a b w ∂B.paths o := by
  have := B.isProbability o
  let L := nativeBrownianGenerator Γ v hd
  have hL : Continuous L := nativeBrownianGenerator_continuous Γ v hd
  have hS := brownian_generator_support Γ v hd hs
  have hi (t : ℝ≥0) := (eval_int (B.paths o) hv (hs.exists_bound_of_continuous hv) t).integrableOn
    (s := A)
  have ho (t : ℝ≥0) := (occ_int (B.paths o) hL hS (show 0 ≤ t from bot_le)).integrableOn
    (s := A)
  have he := (B.martingaleProblem v hd hs o).1.setIntegral_eq hab hA
  change (∫ w in A, v (w a) - occupation L 0 a w ∂B.paths o) =
    ∫ w in A, v (w b) - occupation L 0 b w ∂B.paths o at he
  rw [integral_sub (hi a) (ho a), integral_sub (hi b) (ho b)] at he
  have ht : (∫ w in A, occupation L 0 b w ∂B.paths o) =
      (∫ w in A, occupation L 0 a w ∂B.paths o) +
      (∫ w in A, occupation L a b w ∂B.paths o) := by
    rw [← integral_add (ho a) (occ_int (B.paths o) hL hS hab).integrableOn]
    simp_rw [occ_add hL]
  change _ = ∫ w in A, occupation L a b w ∂B.paths o
  linarith

end BrownianEstimates
end WP.V5.Local.ConformalWitness.AnchoredHull
