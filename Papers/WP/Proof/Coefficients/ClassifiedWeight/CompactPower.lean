import Papers.WP.Proof.Coefficients.ClassifiedWeight.Profile
import Papers.WP.Proof.Volumes.PrefactorIntegration

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.ClassifiedWeight
open Set WP.External WP.RandomGeometry WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.Stage1.ClassifiedCoefficient
open scoped BigOperators

/-- The exact fixed x/physical factors left after the source genus power. -/
def sourceParameterFactor (h0 k sigma u0 v0 c a0 : ℕ) (x : ℝ) : ℝ :=
  x^((a0 : ℤ)-1) * (Z (inverseY x))^(2*(h0 : ℤ)+(k : ℤ)-2*(c : ℤ)+1-(u0 : ℤ)) *
    Real.rpow (r (inverseY x)) (((k : ℝ)-2*(sigma : ℝ)-(u0 : ℝ)-2*(v0 : ℝ)-1)/2)

lemma sourceParameterFactor_continuousOn (h0 k sigma u0 v0 c a0 : ℕ) :
    ContinuousOn (sourceParameterFactor h0 k sigma u0 v0 c a0) (Ioo (0 : ℝ) xCritical) := by
  have hi : ContinuousOn inverseY (Ioo (0 : ℝ) xCritical) := fun x hx =>
    (Analysis.inverseY_analyticAt_interior x ⟨hx.1.le,hx.2⟩).continuousAt.continuousWithinAt
  have hb : MapsTo inverseY (Ioo (0 : ℝ) xCritical) (Ico (0 : ℝ) y₀) :=
    fun x hx => (inverseY_branch x ⟨hx.1.le,hx.2⟩).1
  have hz := Analysis.Z_continuousOn_parameter.comp hi hb
  have hrOn : ContinuousOn r (Ico (0 : ℝ) y₀) :=
    continuousOn_iff_continuous_domRestrict.mpr Analysis.r_continuous_interior
  have hr := hrOn.comp hi hb
  have hxpow := continuousOn_id.zpow₀ ((a0 : ℤ)-1)
    (fun x (hx : x ∈ Ioo (0 : ℝ) xCritical) => Or.inl hx.1.ne')
  have hzpow := hz.zpow₀ (2*(h0 : ℤ)+(k : ℤ)-2*(c : ℤ)+1-(u0 : ℤ))
    (fun x hx => Or.inl (Analysis.marked_Z_pos _ (hb hx)).ne')
  have hrpow := hr.rpow_const (p := (((k : ℝ)-2*(sigma : ℝ)-(u0 : ℝ)-2*(v0 : ℝ)-1)/2))
    (fun x hx => Or.inl (r_pos _ (hb hx)).ne')
  unfold sourceParameterFactor
  simpa only [Pi.mul_def,Function.comp_def,id_eq,Real.rpow_eq_pow] using
    (hxpow.mul hzpow).mul hrpow

lemma sourceParameterFactor_box_bound (h0 k sigma u0 v0 c a0 : ℕ)
    (a b : ℝ) (ha : 0 < a) (hb : b < xCritical) :
    ∃ D : ℝ, 0 < D ∧ ∀ x ∈ Icc a b, |sourceParameterFactor h0 k sigma u0 v0 c a0 x| ≤ D := by
  have hsub : Icc a b ⊆ Ioo (0 : ℝ) xCritical := fun _ hx => ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((sourceParameterFactor_continuousOn h0 k sigma u0 v0 c a0).mono hsub)
  refine ⟨max D 0+1,by positivity,?_⟩
  intro x hx
  have ht : |sourceParameterFactor h0 k sigma u0 v0 c a0 x| ≤ D :=
    by simpa only [Real.norm_eq_abs] using hD x hx
  exact ht.trans ((le_max_left D 0).trans (by linarith))

/-- On the source compact subcritical saddle range and n=O(g), the actual
finite volume weight has EXACT exponent 2c+1-2h0-k+u-w. No physical orbit
integral is identified by this theorem. The compact-factor bound is proved. -/
theorem actual_classified_weight_polynomial_bound (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P)
    (h0 k sigma u0 v0 w c : ℕ) (p : Fin w → ℕ) (h ac kc : Fin c → ℕ)
    (hc : c=1 ∨ c=2) (hp : ∀ i, 1 ≤ p i)
    (hgenus : (∑ i, h i)=h0) (hCarrierSlots : (∑ i, kc i)=k)
    (hCarrier : ∀ i, Stable (h i) (ac i+kc i))
    (hslots : (∑ i, p i)+u0+2*v0+2*sigma=k)
    (hconnected : u0+v0+w+c ≤ k-sigma+1) (L0 : ℝ) (hL0 : 0 ≤ L0)
    (a b N : ℝ) (ha : 0 < a) (hb : b < xCritical) (hN : 0 < N) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ (g n : ℕ),
      graphGenusThreshold h0 k sigma u0 v0 w c ≤ g → (∑ i, ac i) ≤ n →
      M ≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) → (n : ℝ) ≤ N*(g : ℝ) →
      primitiveSaddleX g n ∈ Icc a b →
      ∀ (Lc : ∀ i, Fin (capDegrees u0 v0 i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ)
        (R : ∀ i, Fin (kc i) → ℝ),
      (∀ i t, Lc i t ∈ Icc (0 : ℝ) L0) →
      (∀ i t, Ls i t ∈ Icc (0 : ℝ) L0) →
      (∀ i t, R i t ∈ Icc (0 : ℝ) L0) →
      0 ≤ classifiedLabeledWeight P G h0 k sigma u0 v0 w c p h ac kc g n Lc Ls R ∧
        classifiedLabeledWeight P G h0 k sigma u0 v0 w c p h ac kc g n Lc Ls R ≤
          C*(g : ℝ)^(2*(c : ℤ)+1-2*(h0 : ℤ)-(k : ℤ)+(u0 : ℤ)-(w : ℤ)) := by
  obtain ⟨B,M,hB,hM,hprofile⟩ := actual_classified_weight_fixed_profile P G h0 k sigma u0 v0 w c p h ac kc
    hc hp hgenus hCarrierSlots hCarrier hslots hconnected L0 hL0
  obtain ⟨D,hD,hfactor⟩ := sourceParameterFactor_box_bound h0 k sigma u0 v0 c (∑ i, ac i) a b ha hb
  refine ⟨B*N*D,M,mul_pos (mul_pos hB hN) hD,hM,?_⟩
  intro g n hg ha0 hsize hng hx Lc Ls R hLc hLs hR
  have hprofile' := hprofile g n hg ha0 hsize Lc Ls R hLc hLs hR
  have hg1 : 1 ≤ g := by
    have ht : 0 < 2*(g : ℝ)-1 := lt_of_lt_of_le hM (hsize.trans (min_le_left _ _))
    by_contra hh
    have hz : g=0 := by omega
    simp only [hz,Nat.cast_zero,mul_zero,zero_sub] at ht
    linarith
  have hgR : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  let e : ℤ := 2*(c : ℤ)-2*(h0 : ℤ)-(k : ℤ)+(u0 : ℤ)-(w : ℤ)
  have hpow : 0 ≤ (g : ℝ)^e := (zpow_pos hgR e).le
  have hfac : sourceParameterFactor h0 k sigma u0 v0 c (∑ i, ac i) (primitiveSaddleX g n) ≤ D :=
    (le_abs_self _).trans (hfactor _ hx)
  have he : (g : ℝ)*(g : ℝ)^e =
      (g : ℝ)^(2*(c : ℤ)+1-2*(h0 : ℤ)-(k : ℤ)+(u0 : ℤ)-(w : ℤ)) := by
    calc
      _ = (g : ℝ)^(1 : ℤ)*(g : ℝ)^e := by rw [zpow_one]
      _ = (g : ℝ)^(1+e) := by rw [zpow_add₀ hgR.ne']
      _ = _ := by congr 1; dsimp only [e]; ring
  refine ⟨hprofile'.2.1,?_⟩
  calc
    _ ≤ B*(n : ℝ)*(sourceParameterFactor h0 k sigma u0 v0 c (∑ i, ac i) (primitiveSaddleX g n))*
        (g : ℝ)^e := by simpa only [patternScale,sourceParameterFactor,e,mul_assoc] using hprofile'.2.2
    _ ≤ B*(n : ℝ)*D*(g : ℝ)^e :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (mul_nonneg hB.le (Nat.cast_nonneg n))) hpow
    _ ≤ B*(N*(g : ℝ))*D*(g : ℝ)^e :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hng hB.le) hD.le) hpow
    _ = (B*N*D)*((g : ℝ)*(g : ℝ)^e) := by ring
    _ = _ := by rw [he]

end WP.V5.Stage1.ClassifiedWeight
