import Papers.WP.Proof.Tight.JointTightAssigned
import Papers.WP.Proof.Tight.JointTightCutKernel

/-! The labelled assignment contributes the integral of a product of actual
tight WP masses.  The zero-length part contributes zero by the twist factors. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightAssignedMass
open Set Function MeasureTheory External
open scoped ENNReal
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments TightAssigned

variable {p n k : ℕ} (D : MulticurveCutData p k) (a : Fin n → Fin D.components)
  (L : Fin p → ℝ) (K : Fin n → ℝ)
  (hs : ∀ c, Stable (D.genus c) (D.boundaryCount c))
  (hL : ∀ i, 0 ≤ L i) (hK : ∀ i, 0 ≤ K i)

def mass (x : Fin k → ℝ) : ℝ :=
  ∏ c : Fin D.components, tightVolume jointTightRegions (D.genus c) (D.boundaryCount c)
    (D.assignedCount a c) (D.tightProtectedLengths L x c) (D.assignedLengths a K c)

theorem mass_nonneg (x : Fin k → ℝ) : 0 ≤ mass D a L K x :=
  Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg

include hs in
theorem measurable_mass : Measurable (mass D a L K) := by
  unfold mass
  refine Finset.measurable_fun_prod _ fun c _ => ?_
  refine (TightCutKernel.tight_measurable (hs c) (D.assignedLengths a K c)).comp ?_
  apply measurable_pi_iff.mpr
  intro i
  unfold MulticurveCutData.tightProtectedLengths
  cases (Fintype.equivFin (D.Boundary c)).symm i with
  | inl j => exact measurable_const
  | inr e => exact measurable_pi_apply e.val.1

def contribution (F : (Fin k → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x : Fin k → ℝ in {x | ∀ i, 0 ≤ x i},
    F x * ENNReal.ofReal (mass D a L K x) * ∏ i, ENNReal.ofReal (x i)

include hs in
theorem sum_contribution (F : (Fin k → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∑ a : Fin n → Fin D.components, contribution D a L K F) =
      ∫⁻ x : Fin k → ℝ in {x | ∀ i, 0 ≤ x i},
        F x * ENNReal.ofReal (D.tightCutKernel jointTightRegions L K x) *
          ∏ i, ENNReal.ofReal (x i) := by
  let f := fun (b : Fin n → Fin D.components) (x : Fin k → ℝ) =>
    F x * ENNReal.ofReal (mass D b L K x) * ∏ i, ENNReal.ofReal (x i)
  have hm (b : Fin n → Fin D.components) : Measurable (f b) :=
    (hF.mul (measurable_mass D b L K hs).ennreal_ofReal).mul
      (Finset.measurable_fun_prod _ fun i _ => (measurable_pi_apply i).ennreal_ofReal)
  unfold contribution
  rw [← lintegral_finsetSum _ (fun b _ => hm b)]
  apply lintegral_congr
  intro x
  change (∑ b, f b x) = F x * ENNReal.ofReal (∑ b, mass D b L K x) *
    ∏ i, ENNReal.ofReal (x i)
  rw [ENNReal.ofReal_sum_of_nonneg (fun b _ => mass_nonneg D b L K x),
    Finset.mul_sum, Finset.sum_mul]

variable (x : PositiveLengths k)

def inherited (c : Fin D.components) :=
  inheritedCutLengths (extend D a) c (Fin.append L K) x.val

include hL hK in
lemma append_nonneg (i : Fin (p + n)) : 0 ≤ Fin.append L K i := by
  induction i using Fin.addCases with
  | left i => rw [Fin.append_left]; exact hL i
  | right i => rw [Fin.append_right]; exact hK i

include hL hK in
lemma nonnegative (c : Fin D.components) (i : Fin ((extend D a).boundaryCount c)) :
    0 ≤ inherited D a L K x c i := by
  unfold inherited inheritedCutLengths
  cases (Fintype.equivFin ((extend D a).Boundary c)).symm i with
  | inl j => exact append_nonneg L K hL hK j.val
  | inr e => exact (x.property e.val.1).le

abbrev Child (c : Fin D.components) :=
  actualWPModuli (D.genus c) ((extend D a).boundaryCount c) (inherited D a L K x c)

abbrev measure (c : Fin D.components) :=
  actualWPModuliMeasure (D.genus c) ((extend D a).boundaryCount c) (inherited D a L K x c)

def pieces (c : Fin D.components) : Set (Child D a L K x c) :=
  TightCutKernel.region (inherited D a L K x c) (order D a c) (D.boundaryCount c)

include hs hL hK in
lemma read (c : Fin D.components) :
    MeasurableSet (pieces D a L K x c) ∧
      ((measure D a L K x c) (pieces D a L K x c)).toReal =
        tightVolume jointTightRegions (D.genus c) (D.boundaryCount c) (D.assignedCount a c)
          (D.tightProtectedLengths L x.val c) (D.assignedLengths a K c) :=
  TightCutKernel.measure_region _ (TightAssigned.stable D a c hs)
    (nonnegative D a L K hL hK x c) _ _ (order D a c) (identify D a c L K x.val)

def test (F : (Fin k → ℝ) → ℝ≥0∞) : (∀ c, Child D a L K x c) → ℝ≥0∞ :=
  (Set.pi univ (pieces D a L K x)).indicator (fun _ => F x.val)

include hs hL hK in
lemma measurable_test (F : (Fin k → ℝ) → ℝ≥0∞) : Measurable (test D a L K x F) :=
  measurable_const.indicator
    (MeasurableSet.pi Set.countable_univ fun c _ => (read D a L K hs hL hK x c).1)

set_option maxHeartbeats 1300000 in
-- The inherited boundary order varies with the component of the cut.
include hs hL hK in
theorem integral (F : (Fin k → ℝ) → ℝ≥0∞) :
    (∫⁻ y, test D a L K x F y ∂Measure.pi (measure D a L K x)) =
      F x.val * ENNReal.ofReal (mass D a L K x.val) := by
  classical
  let μ := measure D a L K x
  let U := pieces D a L K x
  have hf (c : Fin D.components) (A : Set (Child D a L K x c)) : μ c A ≠ ∞ :=
    CuspDefect.full_finite (TightAssigned.stable D a c hs) (nonnegative D a L K hL hK x c) A
  let _ (c : Fin D.components) : IsFiniteMeasure (μ c) :=
    ⟨lt_top_iff_ne_top.mpr (hf c univ)⟩
  have hp (s : Finset (Fin D.components)) :
      (∏ c ∈ s, μ c (U c)) = ENNReal.ofReal (∏ c ∈ s, (μ c (U c)).toReal) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert c s hc ih =>
      rw [Finset.prod_insert hc, Finset.prod_insert hc, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (hf c (U c)), ih]
  change (∫⁻ y, (Set.pi univ U).indicator (fun _ => F x.val) y ∂Measure.pi μ) = _
  rw [lintegral_indicator (MeasurableSet.pi Set.countable_univ
    fun c _ => (read D a L K hs hL hK x c).1), setLIntegral_const, Measure.pi_pi, hp]
  unfold mass
  congr 2
  exact Finset.prod_congr rfl fun c _ => (read D a L K hs hL hK x c).2

include hs hL hK in
theorem positive_integral (F : (Fin k → ℝ) → ℝ≥0∞) :
    (∫⁻ x : PositiveLengths k, (∫⁻ y, test D a L K x F y ∂Measure.pi (measure D a L K x)) *
      ∏ i, ENNReal.ofReal (x.val i) ∂positiveLengthMeasure) =
        contribution D a L K F := by
  let U := {x : Fin k → ℝ | ∀ i, 0 < x i}
  let V := {x : Fin k → ℝ | ∀ i, 0 ≤ x i}
  have hU : MeasurableSet U := by
    unfold U
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  have hV : MeasurableSet V := by
    unfold V
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  let T := fun x => F x * ENNReal.ofReal (mass D a L K x) * ∏ i, ENNReal.ofReal (x i)
  calc
    _ = ∫⁻ x : Fin k → ℝ in U, T x := by
      rw [← lintegral_subtype_comap hU]
      apply lintegral_congr
      intro x
      rw [integral D a L K hs hL hK x]
    _ = ∫⁻ x : Fin k → ℝ in V, T x := by
      rw [← lintegral_indicator hU, ← lintegral_indicator hV]
      apply lintegral_congr
      intro x
      by_cases h : x ∈ U
      · exact (indicator_of_mem h T).trans
          (indicator_of_mem (show x ∈ V from fun i => (h i).le) T).symm
      rw [indicator_of_notMem h]
      by_cases h' : x ∈ V
      · rw [indicator_of_mem h']
        obtain ⟨i,hi⟩ := not_forall.mp h
        have hz : (∏ j, ENNReal.ofReal (x j)) = 0 := Finset.prod_eq_zero
          (Finset.mem_univ i) (ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hi))
        exact (show T x = 0 from by unfold T; rw [hz, mul_zero]).symm
      exact (indicator_of_notMem h' T).symm

end WP.V5.GenuineChildCut.TightAssignedMass
end
