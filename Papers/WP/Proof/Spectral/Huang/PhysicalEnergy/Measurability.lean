import Papers.WP.Proof.Spectral.Huang.PhysicalEnergy.Coordinate

/-! Actual Borel spectral tests from the ORIGINAL catalogue measurability.
The none value is totalized to zero, which is excluded by exceptionalTerm.
No new spectral measurability field or classical leaf is added. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.PhysicalEnergy
open WP.External CriticalMeanProof MeasureTheory Set

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (S : SpectralGeometry H)

def eigenvalueOrZero {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (j : ℕ) : ℝ :=
  (S.positiveEigenvalue X j).getD 0

lemma eigenvalueOrZero_nonneg {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (j : ℕ) :
    0≤eigenvalueOrZero S X j := by
  cases he : S.positiveEigenvalue X j with
  | none => simp only [eigenvalueOrZero,he,Option.getD_none];exact le_rfl
  | some E => simpa only [eigenvalueOrZero,he,Option.getD_some] using (S.positive X j E he).le

lemma has_positive_eigenvalue_measurable (g n j : ℕ) :
    MeasurableSet {X : G.Moduli g n (fun _ => 0) | ∃ E : ℝ,S.positiveEigenvalue X j=some E} := by
  have he : {X : G.Moduli g n (fun _ => 0) | ∃ E : ℝ,S.positiveEigenvalue X j=some E}=
      ⋃ N : ℕ,{X | ∃ E : ℝ,S.positiveEigenvalue X j=some E ∧ E≤(N : ℝ)} := by
    ext X
    simp only [mem_ofPred_eq,mem_iUnion]
    constructor
    · rintro ⟨E,hE⟩
      obtain ⟨N,hN⟩ := exists_nat_ge E
      exact ⟨N,E,hE,hN⟩
    · rintro ⟨N,E,hE,_hN⟩
      exact ⟨E,hE⟩
  rw [he]
  exact MeasurableSet.iUnion (fun N => S.measurable_le g n j (N : ℝ))

lemma eigenvalueOrZero_measurable (g n j : ℕ) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => eigenvalueOrZero S X j) := by
  apply measurable_of_Ioi
  intro a
  by_cases ha : a<0
  · have he : (fun X : G.Moduli g n (fun _ => 0) => eigenvalueOrZero S X j) ⁻¹' Ioi a=univ := by
      ext X
      simp only [mem_preimage,mem_Ioi,mem_univ,iff_true]
      exact ha.trans_le (eigenvalueOrZero_nonneg S X j)
    rw [he]
    exact MeasurableSet.univ
  · have he : (fun X : G.Moduli g n (fun _ => 0) => eigenvalueOrZero S X j) ⁻¹' Ioi a=
        {X | ∃ E : ℝ,S.positiveEigenvalue X j=some E} \ {X | ∃ E : ℝ,S.positiveEigenvalue X j=some E ∧ E≤a} := by
      ext X
      cases hX : S.positiveEigenvalue X j with
      | none => simp only [mem_preimage,mem_Ioi,eigenvalueOrZero,hX,Option.getD_none,
          mem_sdiff,mem_ofPred_eq,reduceCtorEq,exists_false,not_false_eq_true,false_and,iff_false]
                exact ha
      | some E => simp [eigenvalueOrZero,hX]

    rw [he]
    exact (has_positive_eigenvalue_measurable S g n j).diff (S.measurable_le g n j a)

lemma actual_exceptional_term_measurable (b : HuangBump) (g n j : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => exceptionalTerm S b X f j) := by
  classical
  have hE := eigenvalueOrZero_measurable S g n j
  have hguard : MeasurableSet {X : G.Moduli g n (fun _ => 0) |
      0<eigenvalueOrZero S X j ∧ eigenvalueOrZero S X j<1/4} :=
    (measurableSet_lt measurable_const hE).inter (measurableSet_lt hE measurable_const)
  have hfun := hf.comp ((MultiplierWindow.multiplier_continuous b).measurable.comp hE)
  have hz : Measurable (fun _ : G.Moduli g n (fun _ => 0) => (0 : ℝ)) := measurable_const
  have he : (fun X : G.Moduli g n (fun _ => 0) => exceptionalTerm S b X f j)=
      (fun X => if 0<eigenvalueOrZero S X j ∧ eigenvalueOrZero S X j<1/4
        then f (exceptionalMultiplier b (eigenvalueOrZero S X j)) else 0) := by
    funext X
    cases hX : S.positiveEigenvalue X j with
    | none => simp [exceptionalTerm,eigenvalueOrZero,hX]
    | some E => simp only [exceptionalTerm,eigenvalueOrZero,hX,Option.getD_some]
  rw [he]
  exact hfun.ite hguard hz

/-- All Borel exceptional tests, including continuous compact physical
pullbacks, are genuinely measurable before any real integral is taken. -/
theorem actual_exceptional_statistic_measurable (b : HuangBump) (g n : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => exceptionalStatistic S b X f) := by
  exact Measurable.tsum (fun j => actual_exceptional_term_measurable S b g n j f hf)

end WP.V5.Spectral.PhysicalEnergy
