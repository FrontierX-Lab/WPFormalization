import Papers.WP.Proof.Geometry.SimpleSmallWaist.LimitTail
import Papers.WP.Proof.Geometry.SimpleSmallWaist.SmallTail
import Papers.WP.Proof.Spectral.Huang.UniformCuspOrbital.AllGenus

/-! Remove the same physical short simple waists from the WP expectation
and the limiting orbital integral. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

universe u v w z

namespace WP.V5.Stage1.SmallWaist

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral Set Filter MeasureTheory

/-- The original short-waist cutoff controls both the all-simple WP
statistic and its limiting integral, together with a uniform first
absolute moment of the full actual fixed-support orbital statistic. -/
theorem original_positive_density_short_waist_removal
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (Top : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H Top)
    (A : AmbientRealization H) (AC : AmbientCurveCompatibility A Top)
    (B : SourceBundle A AC.complete_domain) (W : ClassicalWPSource B)
    (Slices : ClassicalBorderedSlices W)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource Slices M)
    (f : ℝ → ℝ) (T K : ℝ) (hTest : HuangTest f T K)
    (hsmooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (a b : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ G0 : ℕ, 1 ≤ G0 ∧
      (∀ g n : ℕ, G0 ≤ g → (n : ℝ)/(g : ℝ) ∈ Icc a b →
        (Integrable (fun X : G.Moduli g n (fun _ => 0) =>
            huangPrimitiveOrbital H X f T / (g : ℝ)) (wpProbability G g n) ∧
          (∫ X : G.Moduli g n (fun _ => 0),
            |huangPrimitiveOrbital H X f T / (g : ℝ)| ∂wpProbability G g n) ≤ C) ∧
        ∀ d ∈ Icc (0 : ℝ) 1,
          Integrable (fun X : G.Moduli g n (fun _ => 0) => smallStatistic H f d X)
            (wpProbability G g n) ∧
          (∫ X : G.Moduli g n (fun _ => 0), smallStatistic H f d X ∂wpProbability G g n) /
            (g : ℝ) ≤ C * d^2 * (1 + |Real.log d|)) ∧
      ∀ lam ∈ Icc a b, ∀ d ∈ Icc (0 : ℝ) 1,
        IntegrableOn (limitIntegrand P G lam f) (Icc 0 d) ∧
        (∫ x in Icc 0 d, |limitIntegrand P G lam f x|) ≤ C * d^2 * (1 + |Real.log d|) := by
  have hSupport : Function.support f ⊆ Icc (-T) T := by
    intro x hx
    apply abs_le.mp
    by_contra! h
    exact hx (hTest.2.2.2.2.2 x h)
  have hcompact : HasCompactSupport f := by
    change IsCompact (closure (Function.support f))
    exact isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hSupport isClosed_Icc)
  have heven : ∀ x : ℝ, f (-x) = f x := hTest.2.2.2.1
  obtain ⟨Cs,hCs,Gs,hSmall⟩ := simple_small_waist_first_mean H Top MI f hsmooth hcompact heven a b ha
  obtain ⟨Cl,hCl,hLimit⟩ := limiting_small_waist_bound P G f hsmooth hcompact heven a b ha
  obtain ⟨Cm,hCm,Nm,_hNm,hMoment⟩ := CuspUniform.actual_full_orbital_uniform_first_moment_all_genera
    Top MI A AC B W Slices M N f T K hTest hsmooth a ha
  let C := Cs + Cl + max 1 b * Cm
  let G0 := max (max Gs 1) ⌈(Nm : ℝ)/a⌉₊
  have hCfactor : 0 < max (1:ℝ) b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCpos : 0 < C := by dsimp [C]; positivity
  have hCsC : Cs ≤ C := by dsimp [C]; linarith [mul_nonneg hCfactor.le hCm.le]
  have hClC : Cl ≤ C := by dsimp [C]; linarith [mul_nonneg hCfactor.le hCm.le]
  have hCmC : max 1 b * Cm ≤ C := by dsimp [C]; linarith
  have hG : 1 ≤ G0 := (le_max_right Gs 1).trans (le_max_left _ _)
  refine ⟨C,hCpos,G0,hG,?_,?_⟩
  · intro g n hlarge hRatio
    have hg : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g from (hG.trans hlarge))
    have hden : a * (g : ℝ) ≤ (n : ℝ) := (le_div_iff₀ hg).mp hRatio.1
    have hN : (Nm : ℝ)/a ≤ (g : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right (max Gs 1) ⌈(Nm : ℝ)/a⌉₊).trans hlarge)
    have hn : Nm ≤ n := by
      have hle : (Nm : ℝ) ≤ (n : ℝ) := ((div_le_iff₀ ha).mp hN).trans (by simpa [mul_comm] using hden)
      exact_mod_cast hle
    have hnR : 0 < (n : ℝ) := lt_of_lt_of_le (mul_pos ha hg) hden
    obtain ⟨hInt,hBound⟩ := hMoment g n hn hden
    have hEq (X : G.Moduli g n (fun _ => 0)) :
        huangPrimitiveOrbital H X f T / (g : ℝ) =
          ((n : ℝ)/(g : ℝ)) * (huangPrimitiveOrbital H X f T / (n : ℝ)) := by
      field_simp [hg.ne', hnR.ne']
    have hw : 0 ≤ (n : ℝ)/(g : ℝ) := div_nonneg hnR.le hg.le
    have hEvent : Gs ≤ g := ((le_max_left Gs 1).trans (le_max_left _ _)).trans hlarge
    refine ⟨⟨?_,?_⟩,?_⟩
    · simp_rw [hEq]
      exact hInt.const_mul _
    · simp_rw [hEq, abs_mul, abs_of_nonneg hw]
      rw [integral_const_mul]
      exact (mul_le_mul hRatio.2 hBound (integral_nonneg fun _ => abs_nonneg _) (ha.le.trans (hRatio.1.trans hRatio.2))).trans
        ((mul_le_mul_of_nonneg_right (le_max_right _ _) hCm.le).trans hCmC)
    · intro d hd
      obtain ⟨hi,h⟩ := hSmall g hEvent n hRatio d hd
      exact ⟨hi,h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCsC (sq_nonneg d)) (by positivity))⟩
  · intro lam hlam d hd
    obtain ⟨hi,h⟩ := hLimit lam hlam d hd
    exact ⟨hi,h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hClC (sq_nonneg d)) (by positivity))⟩

end WP.V5.Stage1.SmallWaist
