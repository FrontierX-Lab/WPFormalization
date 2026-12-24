import Papers.WP.Proof.Local.FiniteDensityLaw.OriginalNonleadingIntegral
import Papers.WP.Proof.Local.SourceRootFunctional.Actual
import Papers.WP.Proof.Local.FiniteDensityLaw.W9

/-! The uniform single-carrier bound for the complete original expectation,
using every eligible root type, every pattern, and the actual allocation
split of (W.7). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

universe u v w z
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology
namespace WP.V5.Local.FiniteDensityLaw
open WP.External WP.External.HyperbolicPacking WP.Critical
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.SourceSlotRealization WP.V5.ExteriorSource WP.V5.SourceUnbox
open WP.V5.Spectral WP.V5.RootFunctional WP.V5.RawFibre WP.V5.GenuineChildCut
open WP.V5.RootRegularity WP.V5.NativeRootBudget WP.V5.OriginalLeadingPattern WP.V5.Local.ParabolicMean

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
  (F : FibreFamily G)
  (hF : ∀ (a b : ℕ) (st : WP.Stable a b) (L : Fin b → ℝ) (hL : ∀ i, 0 ≤ L i)
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
    (rho : MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
    F a b st L hL R hR j hj f ((S.typeSource a b st).toOriginal L hL (toModuli rho)) =
      WP.V5.ActualSignedFibre.signedFibre
        (WP.V5.ActualCutFibres.representedCoreGroup (W0.typeData a b st).referencePeripheral L rho)
        R j (extendWindowTest f.val))

/-- The finite eligible type/pattern catalogue of the original (W.7).
Unstable types and excessive complexity are excluded in each sum term. -/
private abbrev PatternIndex (M : ℕ) :=
  Σ k : Fin (M+3), Fin (M+3) × Fin (M+3) × FullSlotPattern k.val

private def patternContribution {M : ℕ}
    (I : ∀ {k : ℕ}, SlotPattern k → ∀ h a, WP.Stable h (a+k) → ℝ)
    (i : PatternIndex M) : ℝ :=
  let ⟨k,h,a,p⟩ := i
  (k.val.factorial : ℝ)⁻¹ *
    if 2*h.val+a.val+k.val ≤ M+2 then
      if hp : p.blocks.Nonempty then
        if hr : WP.Stable h.val (a.val+k.val) then I (p.exterior hp) h.val a.val hr else 0
      else 0
    else 0

/-- The complete actual leading contribution, with all original eligible
types and the same slot factor as the full signed WP expectation. -/
def leadingW7Contribution (g n : ℕ)
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j) : ℝ :=
  ∑ i : PatternIndex (rootCap R j),
    patternContribution (fun p h a hr => leadingPatternIntegral F p g n h a hr R hR j hj f) i

/-- The complete actual nonleading contribution in the original measure and
labelling convention. The sum includes every eligible root and pattern. -/
def nonleadingW7Contribution (g n : ℕ)
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j) : ℝ :=
  ∑ i : PatternIndex (rootCap R j),
    patternContribution (fun p h a hr => nonleadingPatternIntegral F p g n h a hr R hR j hj f) i

private theorem sum_original_patternContribution (g n : ℕ)
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j) :
    (∑ i : PatternIndex (rootCap R j),
      patternContribution (fun p h a hr =>
        literalPatternIntegral (n := n) p F g h a hr R hR j hj f) i)
      = literalFullFormula F g n R hR j hj f := by
  unfold literalFullFormula
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  dsimp only [patternContribution]
  by_cases hb : 2*h.val+a.val+k.val ≤ rootCap R j+2
  · simp only [ite_eq_left hb,Finset.mul_sum]
  · simp [hb]

include hF in
/-- The whole eligible signed source catalogue has an exact leading/signed
nonleading partition. Neither genus thresholds nor the test bound select
a smaller physical catalogue. -/
theorem original_w7_formula_partition
    (T : MulticurveTopology.{u,v,w,z} G H) (g n : ℕ) (hs : WP.Stable g n)
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j)
    (hLarge : rootCap R j+2 < g) (f : BorelWindowTest R j) :
    literalFullFormula F g n R hR j hj f =
      leadingW7Contribution F g n R hR j hj f +
        nonleadingW7Contribution F g n R hR j hj f := by
  rw [← sum_original_patternContribution F g n R hR j hj f]
  unfold leadingW7Contribution nonleadingW7Contribution
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨k,h,a,p⟩ _
  dsimp only [patternContribution]
  split_ifs with hBudget hp hr
  · rw [original_pattern_integral_partition W0 S F hF T g n hs R hR j hj hLarge
      (p.exterior hp) h.val a.val hr hBudget f, mul_add]
  all_goals simp

include hF in
/-- One constant controls the summed absolute signed contributions of all
eligible original one-root patterns in (W.7), before all Borel tests. -/
theorem actual_nonleading_w7_bound
    (T : MulticurveTopology.{u,v,w,z} G H)
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j)
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m))
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m in atTop, ∀ (f : BorelWindowTest R j) (K : ℝ),
      0 ≤ K → (∀ t, |f.val t| ≤ K) →
      |nonleadingW7Contribution F (gs m) (ns m) R hR j hj f| ≤ C*K := by
  let I := PatternIndex (rootCap R j)
  let q (i : I) (m : ℕ) (f : BorelWindowTest R j) :=
    patternContribution (fun p h a hr =>
      nonleadingPatternIntegral F p (gs m) (ns m) h a hr R hR j hj f) i
  have hEach (i : I) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop, ∀ (f : BorelWindowTest R j) (K : ℝ),
      0 ≤ K → (∀ t, |f.val t| ≤ K) → |q i m f| ≤ C*K := by
    obtain ⟨k,h,a,p⟩ := i
    dsimp only [q,patternContribution]
    by_cases hBudget : 2*h.val+a.val+k.val ≤ rootCap R j+2
    · by_cases hp : p.blocks.Nonempty
      · by_cases hr : WP.Stable h.val (a.val+k.val)
        · simp only [ite_eq_left hBudget, dite_eq_left hp, dite_eq_left hr]
          obtain ⟨D,hD,hRate⟩ := actual_nonleading_pattern_integral_bound W0 S F hF T R hR j hj
            (p.exterior hp) h.val a.val hr hBudget gs ns hs hg lam hlam hd
          have hk : 0 ≤ ((k.val.factorial : ℝ)⁻¹) := by positivity
          refine ⟨(k.val.factorial : ℝ)⁻¹*D,mul_nonneg hk hD,?_⟩
          filter_upwards [hRate] with m hm
          intro f K hK hTest
          rw [abs_mul,abs_of_nonneg hk,mul_assoc]
          exact mul_le_mul_of_nonneg_left (hm f K hK hTest) hk
        · refine ⟨0,le_rfl,Filter.Eventually.of_forall (fun _ _ _ _ _ => ?_)⟩
          simp [hBudget,hp,hr]
      · refine ⟨0,le_rfl,Filter.Eventually.of_forall (fun _ _ _ _ _ => ?_)⟩
        simp [hBudget,hp]
    · refine ⟨0,le_rfl,Filter.Eventually.of_forall (fun _ _ _ _ _ => ?_)⟩
      simp [hBudget]
  choose B hB hRate using hEach
  have hAll := (Finset.eventually_all (Finset.univ : Finset I)).mpr (fun i _ => hRate i)
  have hSum0 : 0 ≤ ∑ i, B i := Finset.sum_nonneg (fun i _ => hB i)
  refine ⟨1 + ∑ i, B i, by linarith,?_⟩
  filter_upwards [hAll] with m hm
  intro f K hK hTest
  change |∑ i, q i m f| ≤ _
  calc
    _ ≤ ∑ i, |q i m f| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, B i*K := Finset.sum_le_sum (fun i hi => hm i hi f K hK hTest)
    _ = (∑ i, B i)*K := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hK

/-- The original WP expectation has exactly the two actual geometric
allocation contributions, and its complete nonleading part satisfies the
(c=1) rate of Proposition W.4. All source and catalogue data are produced on
the same original Weil–Petersson moduli family. -/
theorem original_single_carrier_nonleading_w4 :
    ∃ F : FibreFamily G,
      (∀ (a b : ℕ) (st : WP.Stable a b) (L : Fin b → ℝ) (hL : ∀ i, 0 ≤ L i)
        (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
        (rho : MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
        F a b st L hL R hR j hj f ((S.typeSource a b st).toOriginal L hL (toModuli rho)) =
          WP.V5.ActualSignedFibre.signedFibre
            (WP.V5.ActualCutFibres.representedCoreGroup (W0.typeData a b st).referencePeripheral L rho)
            R j (extendWindowTest f.val)) ∧
      ∀ (_T : MulticurveTopology.{u,v,w,z} G H) (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j)
        (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m)),
        Tendsto gs atTop atTop →
        ∀ lam : ℝ, 0 < lam → Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam) →
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ m in atTop,
          ∀ (f : BorelWindowTest R j) (K : ℝ), 0 ≤ K → (∀ t, |f.val t| ≤ K) →
          (∫ X, WP.V5.OuterSigned.sourceSigned (A.model (gs m) (ns m) X)
              (hc (gs m) (ns m) X) (SB.regularity (gs m) (ns m) (hs m) X)
              R j (extendWindowTest f.val) ∂wpProbability G (gs m) (ns m)) =
            leadingW7Contribution F (gs m) (ns m) R hR j hj f +
              nonleadingW7Contribution F (gs m) (ns m) R hR j hj f ∧
          |nonleadingW7Contribution F (gs m) (ns m) R hR j hj f| ≤ C*K := by
  obtain ⟨F,hRep,hFormula⟩ := exists_original_probability_literal_W7 W0 S
  refine ⟨F,hRep,?_⟩
  intro T R hR j hj gs ns hs hg lam hlam hd
  obtain ⟨C,hC,hRate⟩ := actual_nonleading_w7_bound W0 S F hRep T R hR j hj gs ns hs hg lam hlam hd
  refine ⟨C,hC,?_⟩
  filter_upwards [hRate, hg.eventually_ge_atTop (rootCap R j+3)] with m hm hLarge
  intro f K hK hTest
  have hG : rootCap R j+2 < gs m := by omega
  exact ⟨(hFormula T (gs m) (ns m) (hs m) R hR j hj hG f).1.trans
      (original_w7_formula_partition W0 S F hRep T (gs m) (ns m) (hs m) R hR j hj hG f),
    hm f K hK hTest⟩

private theorem leading_w7_planar_patterns_sum (F : FibreFamily G) (g n a k : ℕ)
    (hg : 1 ≤ g) (st : WP.Stable 0 (a+k))
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j) :
    (∑ p : SlotPattern k, leadingPatternIntegral F p g n 0 a st R hR j hj f) =
      if hk : 0 < k then leadingPatternIntegral F (discretePattern k hk) g n 0 a st R hR j hj f
      else 0 := by
  by_cases hk : 0 < k
  · rw [dite_eq_left hk]
    apply Finset.sum_eq_single (discretePattern k hk)
    · intro p _ hp
      apply leading_w7_pattern_eq_zero_of_nonplanar_shape F p g n 0 a hg st
      intro h
      exact hp (singleton_blocks_eq_discrete p h.2.1 h.2.2 hk)
    · intro hm
      exact (hm (Finset.mem_univ _)).elim
  · rw [dite_eq_right hk]
    exact Finset.sum_eq_zero (fun p _ => (hk (pattern_order_pos p)).elim)

/-- The original finite leading sum has exactly the planar discrete
contribution of (W.9) for each eligible type. Closed carriers, positive
genus, self-pairs, and nonsingleton exterior blocks cannot add a term. -/
theorem leading_w7_contribution_eq_discrete_sum (F : FibreFamily G) (g n : ℕ) (hg : 1 ≤ g)
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j) :
    leadingW7Contribution F g n R hR j hj f =
      ∑ k : Fin (rootCap R j+3), ∑ a : Fin (rootCap R j+3),
        if a.val+k.val ≤ rootCap R j+2 then
          if hk : 0 < k.val then
            if st : WP.Stable 0 (a.val+k.val) then
              (k.val.factorial : ℝ)⁻¹ *
                leadingPatternIntegral F (discretePattern k.val hk) g n 0 a.val st R hR j hj f
            else 0
          else 0
        else 0 := by
  unfold leadingW7Contribution
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (0 : Fin (rootCap R j+3))]
  · simp only [patternContribution,Fin.val_zero,Nat.mul_zero,Nat.zero_add]
    by_cases hb : a.val+k.val ≤ rootCap R j+2
    · simp only [ite_eq_left hb]
      by_cases st : WP.Stable 0 (a.val+k.val)
      · simp only [dite_eq_left st]
        rw [← Finset.mul_sum]
        let w (p : SlotPattern k.val) := leadingPatternIntegral F p g n 0 a.val st R hR j hj f
        calc
          _ = (k.val.factorial : ℝ)⁻¹ * ∑ p : SlotPattern k.val, w p :=
            congrArg ((k.val.factorial : ℝ)⁻¹ * ·) (FullSlotPattern.sum_complete_eq_exterior w)
          _ = _ := by
            unfold w
            rw [leading_w7_planar_patterns_sum F g n a.val k.val hg st R hR j hj f]
            split_ifs <;> simp
      · by_cases hk : 0 < k.val <;> simp [st,hk]
    · simp [hb]
  · intro h _ hh
    apply Finset.sum_eq_zero
    intro p _
    simp only [patternContribution]
    split_ifs with hBudget hp hr
    · rw [leading_w7_pattern_eq_zero_of_nonplanar_shape F (p.exterior hp) g n h.val a.val hg hr
        (fun hz => hh (Fin.ext hz.1)),mul_zero]
    all_goals exact mul_zero _
  · intro hz
    exact (hz (Finset.mem_univ _)).elim

/-- Dividing the full actual leading part of (W.7) by the physical area
gives precisely the finite sum of the original (W.9) density integrals. -/
theorem leading_w7_contribution_eq_w9_sum (F : FibreFamily G) (g n : ℕ) (hg : 1 ≤ g)
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j) :
    leadingW7Contribution F g n R hR j hj f / physicalArea g n =
      ∑ k : Fin (rootCap R j+3), ∑ a : Fin (rootCap R j+3),
        if a.val+k.val ≤ rootCap R j+2 then
          if hk : 0 < k.val then
            if st : WP.Stable 0 (a.val+k.val) then
              ∫ L : PositiveLengths k.val,
                (sourceWPIntegral F 0 a.val k.val st L.val L.property R hR j hj f /
                  (2*Real.pi^2)^WP.dimension 0 (a.val+k.val)) *
                  finiteLeadingPlanarDensity G a.val k.val hk g n L.val ∂positiveLengthMeasure
            else 0
          else 0
        else 0 := by
  rw [leading_w7_contribution_eq_discrete_sum F g n hg R hR j hj f]
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a _
  split_ifs with hb hk st
  · rw [← leading_planar_w7_contribution_eq_w9_density F a.val k.val g n hk st R hR j hj f]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  all_goals exact zero_div _

end WP.V5.Local.FiniteDensityLaw
