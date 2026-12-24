import Papers.WP.Proof.RandomGeometry.GeneralPlanarLengthTruncatedLaws
import Papers.WP.Proof.Statements.V5.DenseGeometry.ScalarStatements

/-! Finite-type score windows in the proof of Theorem 17.1. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

universe u v w z

namespace WP.V5.Stage1.SupercriticalPlanarScore

open WP WP.External WP.Probability WP.RandomGeometry WP.V5.DenseGeometry
open Filter Set MeasureTheory
open scoped ENNReal NNReal _root_.Topology

/-- The original score window for type `k+2`, expressed in the coordinates
`s = √q_g ℓ` of the original marked length process. -/
def rescaledTypeWindow (s a b : ℝ≥0) (k : ℕ) : RelCompactBorelWindow ℝ≥0 :=
  lengthIocWindow (a * ((k : ℝ≥0) + 1) / s) (b * ((k : ℝ≥0) + 1) / s)

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)

/-- All actual physical curves of the retained finite set of types contribute
with their original multiplicities. -/
def truncatedScoreCounts {g n d : ℕ} (K : ℕ) (s : ℝ≥0) (lo hi : Fin d → ℝ≥0)
    (X : G.Moduli g n (fun _ => 0)) : Fin d → ℕ := fun j =>
  ∑ k : Fin K, (planarLengthPointMeasure H X (pantsLengthScale g n)
    (pantsLengthScale_pos g n) (k.val + 2)).count ℝ≥0 (rescaledTypeWindow s (lo j) (hi j) k.val)

/-- The limiting finite-type rate retains the original area-squared type
weights, with a common supplied positive choice of length units. -/
def truncatedScoreRate (P : PsiTheory) (l : ℝ≥0∞) (K : ℕ) (s a b : ℝ≥0) : ℝ≥0 :=
  ∑ k : Fin K, ((generalPlanarDensityIntensity P l)
    (generalPlanarTypeWindow (k.val+2) (rescaledTypeWindow s a b k.val)).carrier).toNNReal

include C MI in
/-- The actual finite-type score counts converge jointly to independent
Poisson counts, applying the source's marked law before summing types. -/
theorem original_finite_type_score_counts_poisson {d : ℕ} (K : ℕ) (s : ℝ≥0) (hs : 0 < s)
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
    (lo hi : Fin d → ℝ≥0) (hab : ∀ j, lo j ≤ hi j)
    (hdis : Pairwise (fun j m => Disjoint (Ioc (lo j) (hi j)) (Ioc (lo m) (hi m))))
    (l : ℝ≥0∞) (hl : Tendsto (fun g : ℕ => ENNReal.ofReal ((n g : ℝ) / g)) atTop (𝓝 l)) :
    LawConverges (fun g => wpProbability G g (n g))
      (fun g => truncatedScoreCounts H (g := g) (n := n g) K s lo hi)
      (productPoissonMeasure (fun j => truncatedScoreRate P l K s (lo j) (hi j))) id := by
  let e : Fin (d * K) ≃ Fin d × Fin K := finProdFinEquiv.symm
  let k : Fin (d * K) → ℕ := fun i => (e i).2.val + 2
  let w : Fin (d * K) → ℝ≥0 := fun i => (((e i).2.val : ℝ≥0) + 1) / s
  let a : Fin (d * K) → ℝ≥0 := fun i => lo (e i).1 * w i
  let b : Fin (d * K) → ℝ≥0 := fun i => hi (e i).1 * w i
  let X := fun g (Y : G.Moduli g (n g) (fun _ => 0)) => windowCountVector (ℝ≥0 × ℕ)
    (fun i => generalPlanarTypeWindow (k i) (lengthIocWindow (a i) (b i)))
    (generalPlanarMarkedLengthPointProcess H Y)
  let r := windowRates (ℝ≥0 × ℕ) (generalPlanarDensityIntensity P l)
    (fun i => generalPlanarTypeWindow (k i) (lengthIocWindow (a i) (b i)))
  have hscale (i : Fin (d * K)) : 0 < w i := div_pos (by positivity) hs
  have hd : Pairwise (fun i j => k i ≠ k j ∨ Disjoint (Ioc (a i) (b i)) (Ioc (a j) (b j))) := by
    intro i j hij
    by_cases heq : k i = k j
    · right
      have h₂ : (e i).2 = (e j).2 := by
        apply Fin.ext
        dsimp [k] at heq
        omega
      have hw : w i = w j := by simp only [w,h₂]
      have h₁ : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Prod.ext h h₂))
      apply Set.disjoint_left.mpr
      intro x hx hy
      have hxi : x / w j ∈ Ioc (lo (e i).1) (hi (e i).1) := by
        change lo (e i).1 < x / w j ∧ x / w j ≤ hi (e i).1
        change lo (e i).1 * w i < x ∧ x ≤ hi (e i).1 * w i at hx
        rw [hw] at hx
        exact ⟨(lt_div_iff₀ (hscale j)).mpr hx.1,(div_le_iff₀ (hscale j)).mpr hx.2⟩
      have hxj : x / w j ∈ Ioc (lo (e j).1) (hi (e j).1) :=
        ⟨(lt_div_iff₀ (hscale j)).mpr hy.1,(div_le_iff₀ (hscale j)).mpr hy.2⟩
      exact Set.disjoint_left.mp (hdis h₁) hxi hxj
    · exact Or.inl heq
  have hm := generalPlanar_marked_Ioc_mixed_factorials H T C MI k n hn a b
    (fun i => mul_le_mul_of_nonneg_right (hab (e i).1) (by positivity)) hd l hl
  have hX (g : ℕ) : Measurable (X g) := by
    apply Measurable.of_eval
    intro i
    simp only [X,windowCountVector,generalPlanarMarkedLengthPointProcess_rectangle_count]
    exact generalPlanarLengthPointMeasure_Ioc_count_measurable H _
      (pantsLengthScale_pos g (n g)) _ _ _
  have hLaw : LawConverges (fun g => wpProbability G g (n g)) X (productPoissonMeasure r) id := by
    apply factorial_moments_poisson_nonneg
    · exact WP.Spectral.wpProbability_eventually_probability P G n
        ((pants_fast_cusps_tendsto_atTop n hn).eventually_ge_atTop 1)
    · exact Eventually.of_forall (fun g => (hX g).aemeasurable)
    · exact hm
  have hSum := lawConverges_flat_poisson_block_sums (fun g => wpProbability G g (n g)) X e r hLaw
  have hwindow (x y : ℝ≥0) (m : ℕ) : rescaledTypeWindow s x y m =
      lengthIocWindow (x * (((m : ℝ≥0)+1)/s)) (y * (((m : ℝ≥0)+1)/s)) := by
    simp only [rescaledTypeWindow, mul_div_assoc]
  have hc : (fun g (Y : G.Moduli g (n g) (fun _ => 0)) j => ∑ m : Fin K, X g Y (e.symm (j,m))) =
      fun g => truncatedScoreCounts H (g := g) (n := n g) K s lo hi := by
    funext g Y j
    simp only [X,windowCountVector,generalPlanarMarkedLengthPointProcess_rectangle_count,
      k,a,b,w,e.apply_symm_apply,truncatedScoreCounts,hwindow]
  have hr : (fun j => ∑ m : Fin K, r (e.symm (j,m))) =
      fun j => truncatedScoreRate P l K s (lo j) (hi j) := by
    funext j
    simp only [r,windowRates,k,a,b,w,e.apply_symm_apply,truncatedScoreRate,hwindow]
  rw [hc,hr] at hSum
  exact hSum


/-- Summing the physical area-squared weights uses the entire `M₂` moment.
At the source scale its normalization gives the exact quadratic window rate. -/
theorem original_finite_type_score_rates_tendsto (P : PsiTheory) (l : ℝ≥0∞) (hl : l ≠ ∞)
    (s a b : ℝ≥0) (hs : 0 < s) (hNorm : (s : ℝ)^2 = areaMoment P 2 (planarDensitySaddle l))
    (hab : a ≤ b) :
    Tendsto (fun K => truncatedScoreRate P l K s a b) atTop
      (𝓝 (Real.toNNReal ((b : ℝ)^2 - (a : ℝ)^2))) := by
  let x := planarDensitySaddle l
  let f (k : ℕ) := ((k : ℝ) + 1)^2 * generalPlanarTypeWeight P (k+2) x
  let c := ((b : ℝ)^2 - (a : ℝ)^2) / (s : ℝ)^2
  have hd : 0 ≤ (b : ℝ)^2 - (a : ℝ)^2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ a.property (show (a : ℝ) ≤ b from hab) 2)
  have hx : x ∈ Ico 0 xCritical := by
    dsimp only [x]
    rw [planar_density_saddle_finite l hl]
    have hy := (Analysis.densityY_spec l.toReal ENNReal.toReal_nonneg).1
    exact ⟨XR_nonneg_interior _ hy, XR_strictMonoOn hy.2.le (by simp) hy.2⟩
  have hPow (k : ℕ) : Real.rpow ((k : ℝ) + 1) 2 = ((k : ℝ) + 1)^2 := Real.rpow_two _
  have hf : Summable f := by
    simpa only [hPow] using (super_moment_identity P).1 x hx
  have hst : (s : ℝ)^2 ≠ 0 := by exact pow_ne_zero _ (show (0 : ℝ) < s from hs).ne'
  have hLimit := hf.hasSum.tendsto_sum_nat.const_mul c
  have hSum : (∑' k, f k) = (s : ℝ)^2 := by
    simpa only [areaMoment,hPow] using hNorm.symm
  rw [hSum, show c * (s : ℝ)^2 = (b : ℝ)^2 - (a : ℝ)^2 from div_mul_cancel₀ _ hst] at hLimit
  apply NNReal.tendsto_coe.mp
  rw [Real.coe_toNNReal _ hd]
  refine hLimit.congr' (Eventually.of_forall ?_)
  intro K
  rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun k => c * f k) K]
  simp only [truncatedScoreRate,NNReal.coe_sum,rescaledTypeWindow,generalPlanarTypeWindow,lengthIocWindow]
  apply Finset.sum_congr rfl
  intro k _
  rw [general_planar_density_intensity_Ioc]
  have hba : a * ((k.val : ℝ≥0) + 1) / s ≤ b * ((k.val : ℝ≥0) + 1) / s := by
    gcongr
  have hnn : 0 ≤ (((b * ((k.val : ℝ≥0) + 1) / s : ℝ≥0) : ℝ)^2 -
      ((a * ((k.val : ℝ≥0) + 1) / s : ℝ≥0) : ℝ)^2) :=
    sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) (show _ ≤ _ from hba) 2)
  rw [ENNReal.ofReal,ENNReal.toNNReal_coe,Real.coe_toNNReal _
    (mul_nonneg hnn (general_planar_density_type_weight_nonneg P l _))]
  simp only [c,f,x,generalPlanarDensityTypeWeight,NNReal.coe_div,
    NNReal.coe_mul,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one]
  ring

end WP.V5.Stage1.SupercriticalPlanarScore
