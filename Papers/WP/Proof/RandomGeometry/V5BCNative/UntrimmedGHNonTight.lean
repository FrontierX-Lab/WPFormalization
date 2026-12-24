import Papers.WP.Proof.RandomGeometry.V5BCNative.UntrimmedCuspPacking
import Papers.WP.Proof.Geometry.MeasuredScaling.PositiveScaledMetric
import Papers.WP.Proof.Local.T0.ThickPrimitiveWindowBound
import Mathlib.Topology.MetricSpace.GromovHausdorff
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The original rescaled untrimmed balls escape every compact GH family. -/
noncomputable section
open Metric Set Filter Function GromovHausdorff
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Brownian
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.MeasuredGeometry

private def hasUnitPacking (X : GHSpace) (k : ℕ) : Prop :=
  ∃ x : Fin k → X.Rep, Pairwise (fun i j => 1 ≤ dist (x i) (x j))

private theorem unit_packing_bound_near (Y : GHSpace) :
    ∃ M : ℕ, ∀ X : GHSpace, dist X Y < 1/8 →
      ∀ k : ℕ, hasUnitPacking X k → k ≤ M := by
  obtain ⟨M, hM⟩ := WP.V5.RootedHolonomy.totallyBounded_uniform_card_bound
    (univ : Set Y.Rep) isCompact_univ.totallyBounded (1/4) (by norm_num)
  refine ⟨M, ?_⟩
  intro X hXY k hk
  obtain ⟨x, hx⟩ := hk
  obtain ⟨f, g, hf, hg, hdist⟩ := ghDist_eq_hausdorffDist X.Rep Y.Rep
  have hclose : hausdorffDist (range f) (range g) < 1/8 := by
    rw [← hdist, ← dist_ghDist]
    exact hXY
  have hfin : hausdorffEDist (range f) (range g) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (range_nonempty f) (range_nonempty g)
      (isCompact_range hf.continuous).isBounded (isCompact_range hg.continuous).isBounded
  have hchoose (i : Fin k) : ∃ y : Y.Rep, dist (f (x i)) (g y) < 1/8 := by
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ :=
      exists_dist_lt_of_hausdorffDist_lt (mem_range_self (x i)) hclose hfin
    exact ⟨y, hy⟩
  choose y hy using hchoose
  have hsep : Pairwise (fun i j => 2 * (1/4 : ℝ) ≤ dist (y i) (y j)) := by
    intro i j hij
    have ht := dist_triangle (f (x i)) (g (y i)) (f (x j))
    have ht' := dist_triangle (g (y i)) (g (y j)) (f (x j))
    rw [hf.dist_eq] at ht
    rw [hg.dist_eq, dist_comm (g (y j)) (f (x j))] at ht'
    linarith [hx hij, hy i, hy j]
  have hinj : Injective y := by
    intro i j he
    by_contra hij
    have hh := hsep hij
    change 2 * (1/4 : ℝ) ≤ dist (y i) (y j) at hh
    rw [he, dist_self] at hh
    norm_num at hh
  have hcard := (hM (range y) (subset_univ _) (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact hsep (fun e => hne (congrArg y e)))).2
  simpa only [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin] using hcard

private theorem compact_gh_unit_packing_bound (C : Set GHSpace) (hC : IsCompact C) :
    ∃ M : ℕ, ∀ X ∈ C, ∀ k, hasUnitPacking X k → k ≤ M := by
  classical
  obtain ⟨V,hV,hcover⟩ := Metric.totallyBounded_iff.mp hC.totallyBounded (1/8) (by norm_num)
  let : Fintype V := hV.fintype
  have hb (v : V) := unit_packing_bound_near v.val
  choose M hM using hb
  refine ⟨∑ v : V, M v, ?_⟩
  intro X hX k hk
  obtain ⟨v,hv⟩ := mem_iUnion.mp (hcover hX)
  obtain ⟨hv', hXv⟩ := mem_iUnion.mp hv
  exact (hM ⟨v,hv'⟩ X hXv k hk).trans
    (Finset.single_le_sum (f := M) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The compact unit ball of the original distance divided by L, with its
restricted ambient metric. Its unpointed GH class is sufficient to test
failure of compact containment for the pointed balls. -/
def actualUntrimmedUnitBallGH (o : OrbitSurface Γ) (L : ℝ) (hL : 0 < L) : GHSpace :=
  let hP := positiveScaledMetric_proper (α := OrbitSurface Γ) L⁻¹ (inv_pos.mpr hL)
  letI : MetricSpace (OrbitSurface Γ) := positiveScaledMetric L⁻¹ (inv_pos.mpr hL)
  letI : ProperSpace (OrbitSurface Γ) := hP
  letI : Nonempty (closedBall o 1) := ⟨⟨o, by simp⟩⟩
  toGHSpace (closedBall o 1)

omit [IsCancelSMul Γ ℍ] in
private theorem actual_untrimmed_unit_ball_has_packing (o : OrbitSurface Γ) (L : ℝ)
    (hL : 0 < L) (k : ℕ) (x : Fin k → OrbitSurface Γ)
    (hx : ∀ i, dist (x i) o ≤ 3*L/4)
    (hsep : ∀ i j, i ≠ j → L ≤ dist (x i) (x j)) :
    hasUnitPacking (actualUntrimmedUnitBallGH Γ o L hL) k := by
  let hP := positiveScaledMetric_proper (α := OrbitSurface Γ) L⁻¹ (inv_pos.mpr hL)
  let : MetricSpace (OrbitSurface Γ) := positiveScaledMetric L⁻¹ (inv_pos.mpr hL)
  let : ProperSpace (OrbitSurface Γ) := hP
  let : Nonempty (closedBall o 1) := ⟨⟨o, by simp⟩⟩
  let X := closedBall o 1
  change hasUnitPacking (toGHSpace X) k
  let x' (i : Fin k) : X := ⟨x i, by
    change L⁻¹ * _ ≤ 1
    calc
      _ ≤ L⁻¹ * L := mul_le_mul_of_nonneg_left (by linarith [hx i]) (inv_nonneg.mpr hL.le)
      _ = _ := inv_mul_cancel₀ hL.ne'⟩
  have he : toGHSpace X = toGHSpace (toGHSpace X).Rep := (toGHSpace X).toGHSpace_rep.symm
  obtain ⟨e⟩ := toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp he
  refine ⟨fun i => e (x' i), ?_⟩
  intro i j hij
  rw [e.isometry.dist_eq]
  change 1 ≤ L⁻¹ * _
  calc
    _ = L⁻¹ * L := (inv_mul_cancel₀ hL.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsep i j hij) (inv_nonneg.mpr hL.le)

omit [IsCancelSMul Γ ℍ] in
/-- The exact depth and separation bounds at every finite packing size
rule out compact GH containment on the actual untrimmed quotient. -/
theorem original_untrimmed_unit_balls_escape_compact_of_packings
    (o : OrbitSurface Γ) (C : Set GHSpace) (hC : IsCompact C)
    (hPacking : ∀ K : ℕ, ∃ a : ℝ, 0 ≤ a ∧ ∀ L : ℝ, 0 < L → 4*a ≤ L →
      ∃ x : Fin K → OrbitSurface Γ,
        (∀ i, dist (x i) o ≤ 3*L/4) ∧ (∀ i j, i ≠ j → L ≤ dist (x i) (x j))) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ hL : 0 < L,
      actualUntrimmedUnitBallGH Γ o L hL ∉ C := by
  obtain ⟨M, hM⟩ := compact_gh_unit_packing_bound C hC
  obtain ⟨a, ha, hpack⟩ := hPacking (M+1)
  refine ⟨4*a+1, by linarith, ?_⟩
  intro L hL₀ hL hmem
  obtain ⟨x,hx,hsep⟩ := hpack L hL (by linarith)
  have h := hM _ hmem _ (actual_untrimmed_unit_ball_has_packing Γ o L hL _ x hx hsep)
  omega

/-- The actual unit balls of an untrimmed infinite-cusp surface leave every
compact set of GH space as L grows. -/
theorem original_untrimmed_unit_balls_escape_compact [Infinite (ParabolicCuspClass Γ)]
    (o : OrbitSurface Γ) (C : Set GHSpace) (hC : IsCompact C) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ hL : 0 < L,
      actualUntrimmedUnitBallGH Γ o L hL ∉ C :=
  original_untrimmed_unit_balls_escape_compact_of_packings Γ o C hC
    (original_untrimmed_cusp_packing Γ o)

open MeasureTheory

/-- Pointwise eventual escape and measurable compact events imply that
compact containment has vanishing probability. -/
theorem compact_containment_probability_zero_of_ae_escape
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (B : ℕ → Ω → GHSpace) (C : Set GHSpace)
    (hRead : ∀ n, MeasurableSet {ω | B n ω ∈ C})
    (hEscape : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, B n ω ∉ C) :
    Tendsto (fun n => μ.real {ω | B n ω ∈ C}) atTop (𝓝 0) := by
  let A (n : ℕ) := {ω | B n ω ∈ C}
  let f (n : ℕ) := (A n).indicator (fun _ : Ω => (1 : ℝ))
  have hmeas (n : ℕ) : AEStronglyMeasurable (f n) μ :=
    (measurable_const.indicator (hRead n)).aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ ω ∂μ, ‖f n ω‖ ≤ (1 : ℝ) := by
    apply ae_of_all
    intro ω
    by_cases h : ω ∈ A n
    · simp [f, indicator_of_mem h]
    · simp [f, indicator_of_notMem h]
  have hpt : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 ((fun _ : Ω => (0 : ℝ)) ω)) := by
    filter_upwards [hEscape] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [hω] with n hn
    exact (indicator_of_notMem (show ω ∉ A n from hn) (fun _ : Ω => (1 : ℝ))).symm
  have h := tendsto_integral_of_dominated_convergence (fun _ : Ω => (1 : ℝ))
    hmeas (integrable_const _) hbound hpt
  have heq (n : ℕ) : (∫ ω, f n ω ∂μ) = μ.real (A n) := by
    change (∫ ω, (A n).indicator (fun _ : Ω => (1 : ℝ)) ω ∂μ) = _
    rw [integral_indicator_const _ (hRead n), smul_eq_mul, mul_one]
  simpa only [heq, integral_zero] using h

/-- The rescaled untrimmed GH ball laws of any actual infinite-cusp
surface distribution give vanishing probability to every compact GH family.
The measurability condition is the original ball readout on compact events. -/
theorem original_untrimmed_unit_balls_compact_probability_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Δ : Ω → Subgroup SL(2,ℝ)) [∀ ω, DiscreteTopology (Δ ω)] [∀ ω, IsCancelSMul (Δ ω) ℍ]
    (o : ∀ ω, OrbitSurface (Δ ω)) (L : ℕ → ℝ) (hL : ∀ n, 0 < L n)
    (hScale : Tendsto L atTop atTop)
    (hInf : ∀ᵐ ω ∂μ, Infinite (ParabolicCuspClass (Δ ω)))
    (C : Set GHSpace) (hC : IsCompact C)
    (hRead : ∀ n, MeasurableSet {ω | actualUntrimmedUnitBallGH (Δ ω) (o ω) (L n) (hL n) ∈ C}) :
    Tendsto (fun n => μ.real {ω | actualUntrimmedUnitBallGH (Δ ω) (o ω) (L n) (hL n) ∈ C})
      atTop (𝓝 0) := by
  apply compact_containment_probability_zero_of_ae_escape μ _ C hRead
  filter_upwards [hInf] with ω hω
  let : Infinite (ParabolicCuspClass (Δ ω)) := hω
  obtain ⟨L₀,_,hEscape⟩ := original_untrimmed_unit_balls_escape_compact (Δ ω) (o ω) C hC
  filter_upwards [hScale.eventually_ge_atTop L₀] with n hn
  exact hEscape (L n) hn (hL n)

end WP.V5.Brownian
