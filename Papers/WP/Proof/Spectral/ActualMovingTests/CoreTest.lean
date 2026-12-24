import Papers.WP.Proof.Spectral.ActualMovingTests.Coordinate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace WP.V5.Spectral.ActualMovingTests
open Set Filter MeasureTheory
open WP.V5.Task2.CriticalMoving

/-- Literal source formula on [0,a0] with the prescribed zero branch.
Outside [0,a0], no identification with a smooth source extension is asserted. -/
def corePsi (b : HuangMultiplier) (φ : ℝ → ℝ) (c x : ℝ) : ℝ :=
  if x ≤ 1 then 0 else φ (inverseCoordinate b x / c^2)

/-- Literal quotient, including its actual zero value at x=0. -/
def coreXi (b : HuangMultiplier) (φ : ℝ → ℝ) (c x : ℝ) : ℝ := corePsi b φ c x / x

lemma corePsi_of_le_one (b : HuangMultiplier) (φ : ℝ → ℝ) (c : ℝ) {x : ℝ} (hx : x ≤ 1) :
    corePsi b φ c x = 0 := by simp only [corePsi,if_pos hx]

lemma corePsi_of_gt_one (b : HuangMultiplier) (φ : ℝ → ℝ) (c : ℝ) {x : ℝ} (hx : 1 < x) :
    corePsi b φ c x = φ (inverseCoordinate b x / c^2) := by
  simp only [corePsi,if_neg (not_le.mpr hx)]

lemma coreXi_of_le_one (b : HuangMultiplier) (φ : ℝ → ℝ) (c : ℝ) {x : ℝ} (hx : x ≤ 1) :
    coreXi b φ c x = 0 := by rw [coreXi,corePsi_of_le_one b φ c hx,zero_div]

lemma corePsi_eq_mul_coreXi (b : HuangMultiplier) (φ : ℝ → ℝ) (c x : ℝ) :
    corePsi b φ c x = x * coreXi b φ c x := by
  by_cases hx : x=0
  · subst x
    simp only [corePsi_of_le_one b φ c (by norm_num : (0:ℝ)≤1),zero_mul]
  · unfold coreXi
    field_simp

/-- Exact same-function spectral-coordinate identity, including t=0.
The source's positive lower support cutoff implies the sole φ(0)=0 premise. -/
lemma corePsi_coordinate (b : HuangMultiplier) (φ : ℝ → ℝ) (hφ : φ 0=0) (c : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 (1/4)) :
    corePsi b φ c (coordinate b t) = φ (t/c^2) := by
  by_cases hz : t=0
  · subst t
    rw [coordinate_zero,corePsi_of_le_one b φ c le_rfl,zero_div,hφ]
  · have hp : 0<t := lt_of_le_of_ne ht.1 (Ne.symm hz)
    rw [corePsi_of_gt_one b φ c (coordinate_gt_one b hp),inverseCoordinate_coordinate b ht]

/-- Actual source lower-support consequence, on the source spectral range.
The strict threshold uses exactly the stated 'zero below a' condition. -/
lemma corePsi_zero_below_coordinate (b : HuangMultiplier) (φ : ℝ → ℝ)
    (a c : ℝ) (ha : 0<a) (hc : 0<c)
    (hφ : ∀ t : ℝ, 0≤t → t<a → φ t=0) {x : ℝ}
    (hx : x ∈ Icc 0 b.endpoint) (hcut : x < coordinate b (a*c^2)) :
    corePsi b φ c x=0 := by
  by_cases hlow : x≤1
  · exact corePsi_of_le_one b φ c hlow
  · have hx1 : 1<x := lt_of_not_ge hlow
    have hi := inverseCoordinate_mem b ⟨hx1.le,hx.2⟩
    have hnon : 0≤a*c^2 := mul_nonneg ha.le (sq_nonneg c)
    have ht : inverseCoordinate b x < a*c^2 := by
      apply ((coordinate_strictMonoOn b).lt_iff_lt hi.1 hnon).mp
      rw [coordinate_inverseCoordinate b ⟨hx1.le,hx.2⟩]
      exact hcut
    rw [corePsi_of_gt_one b φ c hx1]
    apply hφ _ (div_nonneg hi.1 (sq_nonneg c))
    exact (div_lt_iff₀ (sq_pos_of_pos hc)).mpr ht

lemma coreXi_abs_le (b : HuangMultiplier) (φ : ℝ → ℝ) (c M : ℝ) (hM : 0≤M)
    (hφ : ∀ t : ℝ, 0≤t → |φ t|≤M) {x : ℝ} (hx : x ∈ Icc 0 b.endpoint) :
    |coreXi b φ c x| ≤ M := by
  by_cases hlow : x≤1
  · rw [coreXi_of_le_one b φ c hlow,abs_zero]
    exact hM
  · have hx1 : 1<x := lt_of_not_ge hlow
    have hi := inverseCoordinate_mem b ⟨hx1.le,hx.2⟩
    have hp := hφ (inverseCoordinate b x/c^2) (div_nonneg hi.1 (sq_nonneg c))
    rw [coreXi,corePsi_of_gt_one b φ c hx1,abs_div,abs_of_pos (by linarith : 0<x)]
    exact (div_le_self (abs_nonneg _) hx1.le).trans hp

#print axioms corePsi
#print axioms coreXi
#print axioms corePsi_of_le_one
#print axioms corePsi_of_gt_one
#print axioms coreXi_of_le_one
#print axioms corePsi_eq_mul_coreXi
#print axioms corePsi_coordinate
#print axioms corePsi_zero_below_coordinate
#print axioms coreXi_abs_le
end WP.V5.Spectral.ActualMovingTests
