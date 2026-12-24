import Papers.WP.Proof.Spectral.ActualMovingTests.SmoothInverse
import Papers.WP.Proof.Spectral.ActualMovingTests.CoreTest
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace WP.V5.Spectral.ActualMovingTests
open Set Filter MeasureTheory
open WP.V5.Task2.CriticalMoving
open scoped Topology

/-- A genuine whole-real extension of the source psi, using the SAME
actual global inverse. No regularity of the old raw totalization is claimed. -/
def lawfulPsi (b : HuangMultiplier) (φ : ℝ → ℝ) (c x : ℝ) : ℝ :=
  if x ≤ 1 then 0 else φ (globalInverseCoordinate b x / c^2)

/-- The source quotient, with its actual zero value near the origin. -/
def lawfulXi (b : HuangMultiplier) (φ : ℝ → ℝ) (c x : ℝ) : ℝ :=
  lawfulPsi b φ c x / x

lemma lawfulPsi_eq_core (b : HuangMultiplier) (φ : ℝ → ℝ) (c : ℝ)
    {x : ℝ} (hx : x ∈ Icc 0 b.endpoint) :
    lawfulPsi b φ c x = corePsi b φ c x := by
  by_cases h : x≤1
  · simp only [lawfulPsi,corePsi,ite_eq_left h]
  · have h1 : 1<x := lt_of_not_ge h
    simp only [lawfulPsi,corePsi,ite_eq_right h,
      globalInverseCoordinate_agrees b ⟨h1.le,hx.2⟩]

lemma lawfulXi_eq_core (b : HuangMultiplier) (φ : ℝ → ℝ) (c : ℝ)
    {x : ℝ} (hx : x ∈ Icc 0 b.endpoint) :
    lawfulXi b φ c x = coreXi b φ c x := by
  rw [lawfulXi,coreXi,lawfulPsi_eq_core b φ c hx]

/-- The same positive lower cutoff supplies an OPEN zero neighborhood of
all x≤1, without differentiating the sqrt coordinate at zero. -/
lemma lawfulPsi_zero_below_coordinate (b : HuangMultiplier) (φ : ℝ → ℝ)
    (a c : ℝ) (ha : 0<a) (hc : 0<c)
    (hφ : ∀ t : ℝ, 0≤t → t<a → φ t=0) {x : ℝ}
    (hx : x < coordinate b (a*c^2)) : lawfulPsi b φ c x=0 := by
  by_cases hlow : x≤1
  · simp only [lawfulPsi,ite_eq_left hlow]
  · have hx1 : 1<x := lt_of_not_ge hlow
    have hi := globalInverseCoordinate_spec b hx1.le
    have ht : globalInverseCoordinate b x < a*c^2 := by
      apply ((coordinate_strictMonoOn b).lt_iff_lt hi.1
        (mul_nonneg ha.le (sq_nonneg c))).mp
      rw [hi.2]
      exact hx
    simp only [lawfulPsi,ite_eq_right hlow]
    apply hφ _ (div_nonneg hi.1 (sq_nonneg c))
    exact (div_lt_iff₀ (sq_pos_of_pos hc)).mpr ht

/-- Whole-real smoothness of an actual lawful extension. Smoothness of phi
is required only on its original half-axis. The source's compact-support
or eventual-constant alternative is not needed for this local conclusion. -/
lemma lawfulPsi_contDiff (b : HuangMultiplier) (φ : ℝ → ℝ)
    (a c : ℝ) (ha : 0<a) (hc : 0<c)
    (hφ : ∀ t : ℝ, 0≤t → t<a → φ t=0)
    (hsm : ContDiffOn ℝ (⊤:ℕ∞) φ (Ici 0)) :
    ContDiff ℝ (⊤:ℕ∞) (lawfulPsi b φ c) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x≤1
  · have hcut : x < coordinate b (a*c^2) :=
      hx.trans_lt (coordinate_gt_one b (mul_pos ha (sq_pos_of_pos hc)))
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hcut] with y hy
    exact lawfulPsi_zero_below_coordinate b φ a c ha hc hφ hy
  · have hx1 : 1<x := lt_of_not_ge hx
    have hi := globalInverseCoordinate_spec b hx1.le
    have hp : 0<globalInverseCoordinate b x := by
      by_contra hn
      have hz : globalInverseCoordinate b x=0 := le_antisymm (le_of_not_gt hn) hi.1
      rw [hz,coordinate_zero] at hi
      linarith [hi.2]
    have hj : ContDiffAt ℝ (⊤:ℕ∞) (fun y => globalInverseCoordinate b y/c^2) x :=
      (((globalInverseCoordinate_contDiffOn b) x hx1).contDiffAt
        (Ioi_mem_nhds hx1)).div_const (c^2)
    have harg : 0<globalInverseCoordinate b x/c^2 := div_pos hp (sq_pos_of_pos hc)
    have hs := (hsm _ harg.le).contDiffAt (Ici_mem_nhds harg)
    apply (hs.comp x hj).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx1] with y hy
    change 1<y at hy
    simp only [lawfulPsi,ite_eq_right (not_le.mpr hy),Function.comp_apply]

lemma lawfulXi_contDiff (b : HuangMultiplier) (φ : ℝ → ℝ)
    (a c : ℝ) (ha : 0<a) (hc : 0<c)
    (hφ : ∀ t : ℝ, 0≤t → t<a → φ t=0)
    (hsm : ContDiffOn ℝ (⊤:ℕ∞) φ (Ici 0)) :
    ContDiff ℝ (⊤:ℕ∞) (lawfulXi b φ c) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x=0
  · subst x
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds (by norm_num : (0:ℝ)<1)] with y hy
    change y<1 at hy
    simp only [lawfulXi,lawfulPsi,ite_eq_left hy.le,zero_div]
  · exact ((lawfulPsi_contDiff b φ a c ha hc hφ hsm).contDiffAt.div contDiffAt_id hx)

/-- The original test formula is retained, including t=0. -/
lemma lawfulPsi_coordinate (b : HuangMultiplier) (φ : ℝ → ℝ)
    (hφ : φ 0=0) (c : ℝ) {t : ℝ} (ht : 0≤t) :
    lawfulPsi b φ c (coordinate b t)=φ (t/c^2) := by
  by_cases hz : t=0
  · subst t
    rw [coordinate_zero]
    simp only [lawfulPsi,ite_eq_left le_rfl,zero_div,hφ]
  · have hp : 0<t := lt_of_le_of_ne ht (Ne.symm hz)
    simp only [lawfulPsi,ite_eq_right (not_le.mpr (coordinate_gt_one b hp)),
      globalInverseCoordinate_coordinate b ht]

#print axioms lawfulPsi
#print axioms lawfulXi
#print axioms lawfulPsi_eq_core
#print axioms lawfulXi_eq_core
#print axioms lawfulPsi_zero_below_coordinate
#print axioms lawfulPsi_contDiff
#print axioms lawfulXi_contDiff
#print axioms lawfulPsi_coordinate
end WP.V5.Spectral.ActualMovingTests
