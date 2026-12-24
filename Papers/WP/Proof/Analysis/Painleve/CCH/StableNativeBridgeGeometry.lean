import Papers.WP.Proof.Analysis.Painleve.CCH.StableNativeReconstruction
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Two concrete convex open regions connect a positive real tail to the
selected anti-Stokes boundary, inside both original native domains. -/
noncomputable section
namespace WP.Analysis.PainleveCCHActual
open Set Filter Complex
open WP.External.PainleveAnalytic
open WP.Analysis.PainleveBorel WP.Analysis.PainleveSectorStable
open scoped Topology BoundedContinuousFunction

def bridgeReal (R : ℝ) : Set ℂ :=
  {z | R < z.re ∧ 0 < z.re + z.im ∧ 0 < z.re - z.im}

def bridgeSide (s : Side) (R : ℝ) : Set ℂ :=
  {z | 0 < z.re ∧ R < sideSign s * z.im}

def bridgeDomain (s : Side) (R : ℝ) : Set ℂ := bridgeReal R ∪ bridgeSide s R

lemma bridgeReal_isOpen (R : ℝ) : IsOpen (bridgeReal R) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const (Complex.continuous_re.add Complex.continuous_im)).inter
      (isOpen_lt continuous_const (Complex.continuous_re.sub Complex.continuous_im)))

lemma bridgeSide_isOpen (s : Side) (R : ℝ) : IsOpen (bridgeSide s R) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im))

lemma bridgeDomain_isOpen (s : Side) (R : ℝ) : IsOpen (bridgeDomain s R) :=
  (bridgeReal_isOpen R).union (bridgeSide_isOpen s R)

lemma bridgeReal_convex (R : ℝ) : Convex ℝ (bridgeReal R) := by
  have hplus : IsLinearMap ℝ (fun z : ℂ => z.re + z.im) := by
    constructor
    · intro x y
      simp [Complex.add_re, Complex.add_im]
      ring
    · intro c x
      simp [mul_add]
  have hminus : IsLinearMap ℝ (fun z : ℂ => z.re - z.im) := by
    constructor
    · intro x y
      simp [Complex.add_re, Complex.add_im]
      ring
    · intro c x
      simp [mul_sub]
  exact (convex_halfSpace_re_gt R).inter
    ((convex_halfSpace_gt hplus 0).inter (convex_halfSpace_gt hminus 0))

lemma bridgeSide_convex (s : Side) (R : ℝ) : Convex ℝ (bridgeSide s R) := by
  have hlin : IsLinearMap ℝ (fun z : ℂ => sideSign s * z.im) := by
    constructor
    · intro x y
      simp [Complex.add_im, mul_add]
    · intro c x
      simp
      ring
  exact (convex_halfSpace_re_gt 0).inter (convex_halfSpace_gt hlin R)

lemma bridgeDomain_preconnected (s : Side) {R : ℝ} (hR : 0 < R) :
    IsPreconnected (bridgeDomain s R) := by
  let z : ℂ := (2 * R + 2 : ℝ) + ((sideSign s * (R + 1) : ℝ) : ℂ) * I
  have hz₁ : z ∈ bridgeReal R := by
    suffices h : R < 2 * R + 2 ∧
        0 < (2 * R + 2) + sideSign s * (R + 1) ∧
        0 < (2 * R + 2) - sideSign s * (R + 1) by
      simpa [z, bridgeReal, Complex.mul_re, Complex.mul_im] using h
    cases s <;> norm_num only [sideSign, one_mul, neg_one_mul] <;>
      exact ⟨by linarith, by linarith, by linarith⟩
  have hz₂ : z ∈ bridgeSide s R := by
    cases s <;> simp [z, bridgeSide, sideSign, Complex.mul_re, Complex.mul_im] <;> linarith
  exact (bridgeReal_convex R).isPreconnected.union z hz₁ hz₂ (bridgeSide_convex s R).isPreconnected

lemma bridgeDomain_subset_interior (s : Side) {R B : ℝ} (hB : 0 < B) (hRB : R ≤ B) :
    bridgeDomain s B ⊆ stableInterior s R := by
  intro z hz
  rcases hz with hz | hz
  · have hrep : 0 < z.re := hB.trans hz.1
    refine ⟨hrep, ?_, hRB.trans_lt (hz.1.trans_le (Complex.re_le_norm z))⟩
    cases s <;> simp only [sideSign, one_mul, neg_one_mul] <;> linarith [hz.2.1, hz.2.2]
  · have hsig : sideSign s * z.im ≤ ‖z‖ := by
      cases s <;> simp only [sideSign, one_mul, neg_one_mul]
      · exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
      · exact (neg_le_abs _).trans (Complex.abs_im_le_norm _)
    exact ⟨hz.1, by linarith [hz.1, hz.2], hRB.trans_lt (hz.2.trans_le hsig)⟩

lemma right_arg_quarter {z : ℂ} (hz : 0 < z.re)
    (hplus : 0 < z.re + z.im) (hminus : 0 < z.re - z.im) :
    |z.arg| ≤ Real.pi / 4 := by
  have ha := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have hatan : Real.arctan (z.im / z.re) = z.arg := by
    rw [← Complex.tan_arg]
    exact Real.arctan_tan (abs_lt.mp ha).1 (abs_lt.mp ha).2
  have hratio : |z.im / z.re| ≤ 1 := by
    rw [abs_div, abs_of_pos hz]
    exact (div_le_one hz).mpr (abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [← hatan, abs_le]
  constructor
  · have h := Real.arctan_le_arctan_iff.mpr (abs_le.mp hratio).1
    simpa only [Real.arctan_neg, Real.arctan_one] using h
  · have h := Real.arctan_le_arctan_iff.mpr (abs_le.mp hratio).2
    simpa only [Real.arctan_one] using h

lemma native_polar (z : ℂ) : z = ray z.arg ‖z‖ := by
  rw [ray, mul_comm I (z.arg : ℂ), Complex.norm_mul_exp_arg_mul_I]

lemma bridgeDomain_subset_nativeDomain (s : Side) {R B : ℝ} (hB : 0 < B) (hRB : R ≤ B) :
    bridgeDomain s B ⊆ nativeDomain s (Real.pi / 8) R := by
  intro z hz
  have hzU := bridgeDomain_subset_interior s hB hRB hz
  refine ⟨‖z‖, z.arg, hzU.2.2, ?_, ?_, native_polar z⟩
  · rcases hz with hz | hz
    · have ha := right_arg_quarter (hB.trans hz.1) hz.2.1 hz.2.2
      cases s <;> simp only [sideSign, one_mul, neg_one_mul] <;>
        linarith [(abs_le.mp ha).1, (abs_le.mp ha).2, Real.pi_pos]
    · have hnonneg : 0 ≤ sideSign s * z.arg := by
        cases s <;> simp only [bridgeSide, mem_ofPred_eq, sideSign, one_mul, neg_one_mul] at hz ⊢
        · exact Complex.arg_nonneg_iff.mpr (by linarith [hz.2])
        · have hn := Complex.arg_neg_iff.mpr (show z.im < 0 by linarith [hz.2])
          linarith
      linarith [Real.pi_pos]
  · rcases hz with hz | hz
    · have ha := right_arg_quarter (hB.trans hz.1) hz.2.1 hz.2.2
      cases s <;> simp only [sideSign, one_mul, neg_one_mul] <;>
        linarith [(abs_le.mp ha).1, (abs_le.mp ha).2, Real.pi_pos]
    · have ha := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz.1)
      cases s <;> simp only [sideSign, one_mul, neg_one_mul] <;>
        linarith [(abs_lt.mp ha).1, (abs_lt.mp ha).2, Real.pi_pos]

lemma positiveReal_mem_bridgeDomain (s : Side) {R t : ℝ} (hR : 0 < R) (ht : R < t) :
    (t : ℂ) ∈ bridgeDomain s R := by
  left
  simpa only [bridgeReal, mem_ofPred_eq, Complex.ofReal_re, Complex.ofReal_im,
    add_zero, sub_zero] using And.intro ht (And.intro (hR.trans ht) (hR.trans ht))

lemma selected_mem_nativeDomain (s : Side) {R t : ℝ} (ht : R < t) :
    ray (sideSign s * Real.pi / 2) t ∈ nativeDomain s (Real.pi / 8) R := by
  refine ⟨t, sideSign s * Real.pi / 2, ht, ?_, ?_, rfl⟩
  all_goals cases s <;> norm_num [sideSign] <;> linarith [Real.pi_pos]

lemma selected_positive_shift_mem_bridgeDomain (s : Side) {R t ε : ℝ}
    (ht : R < t) (hε : 0 < ε) :
    (ε : ℂ) + ray (sideSign s * Real.pi / 2) t ∈ bridgeDomain s R := by
  right
  simpa only [bridgeSide, mem_ofPred_eq, Complex.add_re, Complex.ofReal_re,
    selectedRay_re, add_zero, Complex.add_im, Complex.ofReal_im, zero_add,
    selectedRay_signed_im] using And.intro hε ht

end WP.Analysis.PainleveCCHActual
