import Papers.WP.Proof.Spectral.ActualOrbitalAnalytic.ActualOrbitalHolomorphic
import Papers.WP.Proof.Spectral.ActualWPHeatExpectation.ActualShortCoreSimpleComparison
import Papers.WP.Proof.Geometry.SimpleSmallWaist.FullL1

/-! The genuine complex FULL simple-primitive heat, retaining ALL positive
repetitions, and its exact identification with the original real simple
statistic in both components. The raw actual SL class dictionary is proved. -/
noncomputable section
set_option autoImplicit false
universe u v w a
open Set MeasureTheory
open scoped BigOperators MatrixGroups UpperHalfPlane Topology
namespace WP.V5.Stage1.RegularizedHeat.SimpleHeat
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Stage1.RegularizedHeat.HeatExpectation
open WP.V5.Stage1.RegularizedHeat.HeatAnalytic WP.V5.Stage1.OrbitalGaussian
open WP.Task2.CoefficientsWindows

def complexWaistWeight (chi : ℝ → ℝ) (z : ℂ) (ell : ℝ) : ℂ :=
  ∑' n : ℕ, cutoffHeatRepetition ell chi z n

open Classical in
def complexSimpleStatistic {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    (H : HyperbolicCurveGeometry.{u, v, w} G) (chi : ℝ → ℝ) (z : ℂ)
    {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) : ℂ :=
  ∑' gamma : H.Primitive g n X,
    if H.simple gamma then complexWaistWeight chi z (H.length gamma) else 0

open Classical in
def actualSimpleClassHeat (Gamma : Subgroup SL(2, ℝ)) (chi : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∑' c : Classes.Primitive Gamma, if Set.InjOn (OrbitSurface.projection Gamma ∘
    (Classes.representative Gamma c).axis) (Ico 0 (Classes.length Gamma c)) then
      complexWaistWeight chi z (Classes.length Gamma c) else 0

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, a} G H)
  (AC : AmbientCurveCompatibility A T) {g n : ℕ}
  (X : G.Moduli g n (fun _ => 0))
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

include AC in
theorem complexSimpleStatistic_eq_actual_classes (chi : ℝ → ℝ) (z : ℂ) :
    complexSimpleStatistic H chi z X = actualSimpleClassHeat l.group chi z := by
  classical
  let e := ambientPrimitiveClassEquiv A T AC X l
  rw [complexSimpleStatistic, actualSimpleClassHeat, ← e.tsum_eq]
  apply tsum_congr
  intro gamma
  dsimp [e]
  rw [ambientPrimitiveClassEquiv_simple_iff A T AC X l gamma]
  simp only [ambientPrimitiveClassEquiv_length]

variable [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (hf : OrbitSurface.area l.group univ ≠ ⊤)
  (chi : ℝ → ℝ) (hchi : ∀ u, 0 ≤ chi u ∧ chi u ≤ 1) (z : ℂ) (hz : 0 < z.re)
include AC hf hchi hz

theorem ambient_full_product_norm_summable :
    Summable (fun p : H.Primitive g n X × ℕ =>
      ‖cutoffHeatRepetition (H.length p.1) chi z p.2‖) := by
  let e := ambientPrimitiveClassEquiv A T AC X l
  have hs := (e.prodCongr (Equiv.refl ℕ)).summable_iff.mpr
    (bounded_cutoff_absolute_summable l.group hf chi hchi z hz)
  change Summable (fun p : H.Primitive g n X × ℕ =>
    ‖cutoffHeatRepetition (Classes.length l.group (e p.1)) chi z p.2‖) at hs
  dsimp [e] at hs
  simpa only [ambientPrimitiveClassEquiv_length] using hs

open Classical in
theorem simple_outer_norm_summable :
    Summable (fun gamma : H.Primitive g n X =>
      ‖if H.simple gamma then complexWaistWeight chi z (H.length gamma) else 0‖) := by
  classical
  have hs := ambient_full_product_norm_summable A T AC X l hf chi hchi z hz
  apply hs.prod.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro gamma
  by_cases hg : H.simple gamma
  · simp only [ite_eq_left hg, complexWaistWeight]
    exact norm_tsum_le_tsum_norm (hs.prod_factor gamma)
  · simp only [ite_eq_right hg, norm_zero]
    exact tsum_nonneg (fun _ => norm_nonneg _)

theorem complexSimpleStatistic_re :
    (complexSimpleStatistic H chi z X).re =
      SmallWaist.fullStatistic H (fun u => (1 - chi u) * (geodesicHeatKernel z u).re) X := by
  classical
  have hs := ambient_full_product_norm_summable A T AC X l hf chi hchi z hz
  rw [complexSimpleStatistic, Complex.re_tsum
    (simple_outer_norm_summable A T AC X l hf chi hchi z hz).of_norm]
  unfold SmallWaist.fullStatistic
  apply tsum_congr
  intro gamma
  by_cases hg : H.simple gamma
  · simp only [ite_eq_left hg, complexWaistWeight]
    rw [Complex.re_tsum (hs.prod_factor gamma).of_norm]
    unfold simpleWaistWeight
    apply tsum_congr
    intro k
    simp only [cutoffHeatRepetition, Complex.div_ofReal_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  · simp only [ite_eq_right hg, Complex.zero_re]

theorem complexSimpleStatistic_im :
    (complexSimpleStatistic H chi z X).im =
      SmallWaist.fullStatistic H (fun u => (1 - chi u) * (geodesicHeatKernel z u).im) X := by
  classical
  have hs := ambient_full_product_norm_summable A T AC X l hf chi hchi z hz
  rw [complexSimpleStatistic, Complex.im_tsum
    (simple_outer_norm_summable A T AC X l hf chi hchi z hz).of_norm]
  unfold SmallWaist.fullStatistic
  apply tsum_congr
  intro gamma
  by_cases hg : H.simple gamma
  · simp only [ite_eq_left hg, complexWaistWeight]
    rw [Complex.im_tsum (hs.prod_factor gamma).of_norm]
    unfold simpleWaistWeight
    apply tsum_congr
    intro k
    simp only [cutoffHeatRepetition, Complex.div_ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul]
    ring
  · simp only [ite_eq_right hg, Complex.zero_im]

end WP.V5.Stage1.RegularizedHeat.SimpleHeat
