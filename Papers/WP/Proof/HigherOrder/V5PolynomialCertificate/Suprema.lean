import Papers.WP.Proof.HigherOrder.V5PolynomialCertificate.KernelMoments

/-! Actual polynomially normalized suprema are finite, using the existing
proved polynomial-weight hierarchy invariant. The suprema are not hypotheses. -/
set_option maxHeartbeats 2000000
noncomputable section
namespace WP.V5.PolynomialCertificate
open scoped ENNReal
open Set WP.HigherOrder WP.V5.Task2.HigherOrder
open WP.V5.Task2.HigherOrder.Remaining

theorem reference_suprema_finite_at_large_scale (P : PsiTheory) :
    ∃ M0 : ℝ, 0 < M0 ∧ ∀ M : ℕ, M0 ≤ (M : ℝ) →
      ∀ row j, rawCoefficientSup P kernelReferenceDomain M j row ≠ ⊤ := by
  obtain ⟨K, A₀, hΩ, hΩv, hcover, hρ, hK, hA₀, hR, hunit, hraw,
    hR0, hR', hA, hAb, hcoef, hbound, hcrit, hmom, hsmallA, hsmallB, hphysical⟩ :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      ComplexCanonical.common_complex_canonical_inputs))
  obtain ⟨T, hT, hsmall⟩ := hsmallB P
  obtain ⟨B, M0, hB, hM0, hInv⟩ :=
    ComplexCanonical.hierarchyJet_auxiliary_norm_invariant _ K A₀ hρ hK hA₀
  let b : ℕ := ⌈B+2*T*A₀⌉₊
  have hb : B+2*T*A₀ ≤ (b : ℝ) := Nat.le_ceil _
  obtain ⟨U, h0, hfixed, hU, C, D, hC, hD, hgeometric⟩ :=
    auxiliaryMajorantSolution_exists b
  refine ⟨M0, hM0, ?_⟩
  intro M hM
  have hTables (z : ℂ) (hz : z ∈ kernelReferenceDomain) (j : ℕ) :
      ComplexCanonical.JetMajorantInvariant (M : ℝ) j
        (ComplexCanonical.hierarchyJet P kernelReferenceRoot z j) U := by
    apply hInv P _ z (fun l => (hbound z hz l).2.1)
      (fun l => (hbound z hz l).2.2) (hAb z hz).2.1 (hAb z hz).2.2 T hT
      (fun g d hs => hsmall g d hs z hz) b hb U h0 hfixed hU (M : ℝ) hM j
  have hprof (j : ℕ) (d : List ℕ) (hd : 1 ≤ d.length)
      (z : ℂ) (hz : z ∈ kernelReferenceDomain) :
      ‖ComplexCanonical.profileCoefficient P kernelReferenceRoot z d j‖ /
        profileOrderWeight (M : ℝ) j d^(2*j) ≤
      PowerSeries.coeff j (auxiliarySolutionUnit U 2) := by
    apply (div_le_iff₀ (by
      have : (0 : ℝ) < d.length := by exact_mod_cast (by omega : 0 < d.length)
      unfold profileOrderWeight
      positivity)).mpr
    simpa only [ComplexCanonical.profileCoefficient, mul_comm] using (hTables z hz j).1 j le_rfl d hd
  have hcusp (j p : ℕ) (hp : 1 ≤ p)
      (z : ℂ) (hz : z ∈ kernelReferenceDomain) :
      ‖ComplexCanonical.cuspCoefficient P kernelReferenceRoot z p j‖ /
        scalarOrderWeight (M : ℝ) j p^(2*j) ≤
      PowerSeries.coeff j (auxiliarySolutionUnit U 3) := by
    apply (div_le_iff₀ (by
      have : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      unfold scalarOrderWeight
      positivity)).mpr
    simpa only [ComplexCanonical.cuspCoefficient, mul_comm] using (hTables z hz j).2.1 j le_rfl p hp
  have hgenus (j p : ℕ) (hp : 2 ≤ p)
      (z : ℂ) (hz : z ∈ kernelReferenceDomain) :
      ‖ComplexCanonical.genusCoefficient P kernelReferenceRoot z p j‖ /
        scalarOrderWeight (M : ℝ) j p^(2*j) ≤
      PowerSeries.coeff j (auxiliarySolutionUnit U 4) := by
    apply (div_le_iff₀ (by
      have : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      unfold scalarOrderWeight
      positivity)).mpr
    simpa only [ComplexCanonical.genusCoefficient, mul_comm] using (hTables z hz j).2.2.1 j le_rfl p hp
  have hdescent (j : ℕ) (z : ℂ) (hz : z ∈ kernelReferenceDomain) :
      ‖ComplexCanonical.genusCoefficient P kernelReferenceRoot z 1 j‖ /
        scalarOrderWeight (M : ℝ) j 1^(2*j) ≤
      PowerSeries.coeff j (auxiliarySolutionUnit U 6) := by
    apply (div_le_iff₀ (by unfold scalarOrderWeight; positivity)).mpr
    simpa only [ComplexCanonical.genusCoefficient, mul_comm] using (hTables z hz j).2.2.2 j le_rfl
  intro row j
  cases row with
  | profile =>
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    change (⨆ d : List ℕ, ⨆ (_ : 1 ≤ d.length), ⨆ z ∈ kernelReferenceDomain,
      ENNReal.ofReal _) ≤ ENNReal.ofReal _
    exact iSup_le fun d => iSup_le fun hd => iSup_le fun z => iSup_le fun hz =>
      ENNReal.ofReal_le_ofReal (hprof j d hd z hz)
  | cusp =>
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    change (⨆ p : ℕ, ⨆ (_ : 1 ≤ p), ⨆ z ∈ kernelReferenceDomain,
      ENNReal.ofReal _) ≤ ENNReal.ofReal _
    exact iSup_le fun p => iSup_le fun hp => iSup_le fun z => iSup_le fun hz =>
      ENNReal.ofReal_le_ofReal (hcusp j p hp z hz)
  | genus =>
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    change (⨆ p : ℕ, ⨆ (_ : 2 ≤ p), ⨆ z ∈ kernelReferenceDomain,
      ENNReal.ofReal _) ≤ ENNReal.ofReal _
    exact iSup_le fun p => iSup_le fun hp => iSup_le fun z => iSup_le fun hz =>
      ENNReal.ofReal_le_ofReal (hgenus j p hp z hz)
  | descent =>
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    change (⨆ z ∈ kernelReferenceDomain, ENNReal.ofReal _) ≤ ENNReal.ofReal _
    exact iSup_le fun z => iSup_le fun hz => ENNReal.ofReal_le_ofReal (hdescent j z hz)

theorem raw_sup_zero (P : PsiTheory) (Ω : Set ℂ) (hΩ : Ω.Nonempty)
    (M : ℕ) (row : FourRow) : rawCoefficientSup P Ω M 0 row = 1 := by
  obtain ⟨z, hz⟩ := hΩ
  cases row with
  | profile =>
    simp only [rawCoefficientSup, ComplexCanonical.profileCoefficient_zero,
      norm_one, mul_zero, pow_zero, div_one, ENNReal.ofReal_one]
    apply le_antisymm
    · exact iSup_le fun d => iSup_le fun hd => iSup_le fun w => iSup_le fun hw => le_rfl
    · exact le_iSup_of_le [0] (le_iSup_of_le (by decide)
        (le_iSup_of_le z (le_iSup_of_le hz le_rfl)))
  | cusp =>
    simp only [rawCoefficientSup, ComplexCanonical.cuspCoefficient_zero,
      norm_one, mul_zero, pow_zero, div_one, ENNReal.ofReal_one]
    apply le_antisymm
    · exact iSup_le fun p => iSup_le fun hp => iSup_le fun w => iSup_le fun hw => le_rfl
    · exact le_iSup_of_le 1 (le_iSup_of_le le_rfl
        (le_iSup_of_le z (le_iSup_of_le hz le_rfl)))
  | genus =>
    simp only [rawCoefficientSup, ComplexCanonical.genusCoefficient_zero,
      norm_one, mul_zero, pow_zero, div_one, ENNReal.ofReal_one]
    apply le_antisymm
    · exact iSup_le fun p => iSup_le fun hp => iSup_le fun w => iSup_le fun hw => le_rfl
    · exact le_iSup_of_le 2 (le_iSup_of_le le_rfl
        (le_iSup_of_le z (le_iSup_of_le hz le_rfl)))
  | descent =>
    simp only [rawCoefficientSup, ComplexCanonical.genusCoefficient_zero,
      norm_one, mul_zero, pow_zero, div_one, ENNReal.ofReal_one]
    apply le_antisymm
    · exact iSup_le fun w => iSup_le fun hw => le_rfl
    · exact le_iSup_of_le z (le_iSup_of_le hz le_rfl)

/-- Literal real representatives, used only after finiteness is proved. -/
def coefficientSupSeries (P : PsiTheory) (Ω : Set ℂ) (M : ℕ) : FourSeries :=
  fun row => PowerSeries.mk fun j => (rawCoefficientSup P Ω M j row).toReal

theorem coefficientSupSeries_represents (P : PsiTheory) (Ω : Set ℂ) (M : ℕ)
    (hfinite : ∀ row j, rawCoefficientSup P Ω M j row ≠ ⊤) :
    RepresentsCoefficientSup P Ω M (coefficientSupSeries P Ω M) := by
  intro row j
  refine ⟨hfinite row j, ?_, ?_⟩
  · simpa only [coefficientSupSeries, PowerSeries.coeff_mk] using
      (ENNReal.toReal_nonneg : 0 ≤ (rawCoefficientSup P Ω M j row).toReal)
  · simpa only [coefficientSupSeries, PowerSeries.coeff_mk] using
      ENNReal.ofReal_toReal (hfinite row j)

theorem coefficientSupSeries_constant (P : PsiTheory) (Ω : Set ℂ) (hΩ : Ω.Nonempty)
    (M : ℕ) (row : FourRow) :
    PowerSeries.constantCoeff (coefficientSupSeries P Ω M row) = 1 := by
  simp only [coefficientSupSeries, PowerSeries.constantCoeff_mk, raw_sup_zero P Ω hΩ,
    ENNReal.toReal_one]

private theorem real_le_of_ofReal_le_representative (x c : ℝ) (hx : 0 ≤ x)
    (hc : 0 ≤ c) (u : ℝ≥0∞) (hu : u ≠ ⊤) (hrep : ENNReal.ofReal c = u)
    (hxu : ENNReal.ofReal x ≤ u) : x ≤ c := by
  have h := ENNReal.toReal_mono hu hxu
  rw [ENNReal.toReal_ofReal hx, ← hrep, ENNReal.toReal_ofReal hc] at h
  exact h

theorem profile_norm_le_representative (P : PsiTheory) (Ω : Set ℂ) (M : ℕ)
    (a : FourSeries) (ha : RepresentsCoefficientSup P Ω M a)
    (j : ℕ) (d : List ℕ) (hd : 1 ≤ d.length) (z : ℂ) (hz : z ∈ Ω) :
    ‖ComplexCanonical.profileCoefficient P kernelReferenceRoot z d j‖ ≤
      profileOrderWeight (M : ℝ) j d^(2*j)*PowerSeries.coeff j (a .profile) := by
  have hden : 0 < profileOrderWeight (M : ℝ) j d^(2*j) := by
    have : (0 : ℝ) < d.length := by exact_mod_cast (by omega : 0 < d.length)
    unfold profileOrderWeight
    positivity
  have hh := real_le_of_ofReal_le_representative _ _ (div_nonneg (norm_nonneg _) hden.le)
    (ha .profile j).2.1 _ (ha .profile j).1 (ha .profile j).2.2
    (le_iSup_of_le d (le_iSup_of_le hd (le_iSup_of_le z (le_iSup_of_le hz le_rfl))))
  exact ((div_le_iff₀ hden).mp hh).trans_eq (mul_comm _ _)

theorem cusp_norm_le_representative (P : PsiTheory) (Ω : Set ℂ) (M : ℕ)
    (a : FourSeries) (ha : RepresentsCoefficientSup P Ω M a)
    (j p : ℕ) (hp : 1 ≤ p) (z : ℂ) (hz : z ∈ Ω) :
    ‖ComplexCanonical.cuspCoefficient P kernelReferenceRoot z p j‖ ≤
      scalarOrderWeight (M : ℝ) j p^(2*j)*PowerSeries.coeff j (a .cusp) := by
  have hden : 0 < scalarOrderWeight (M : ℝ) j p^(2*j) := by
    have : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    unfold scalarOrderWeight
    positivity
  have hh := real_le_of_ofReal_le_representative _ _ (div_nonneg (norm_nonneg _) hden.le)
    (ha .cusp j).2.1 _ (ha .cusp j).1 (ha .cusp j).2.2
    (le_iSup_of_le p (le_iSup_of_le hp (le_iSup_of_le z (le_iSup_of_le hz le_rfl))))
  exact ((div_le_iff₀ hden).mp hh).trans_eq (mul_comm _ _)

theorem genus_norm_le_representative (P : PsiTheory) (Ω : Set ℂ) (M : ℕ)
    (a : FourSeries) (ha : RepresentsCoefficientSup P Ω M a)
    (j p : ℕ) (hp : 2 ≤ p) (z : ℂ) (hz : z ∈ Ω) :
    ‖ComplexCanonical.genusCoefficient P kernelReferenceRoot z p j‖ ≤
      scalarOrderWeight (M : ℝ) j p^(2*j)*PowerSeries.coeff j (a .genus) := by
  have hden : 0 < scalarOrderWeight (M : ℝ) j p^(2*j) := by
    have : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    unfold scalarOrderWeight
    positivity
  have hh := real_le_of_ofReal_le_representative _ _ (div_nonneg (norm_nonneg _) hden.le)
    (ha .genus j).2.1 _ (ha .genus j).1 (ha .genus j).2.2
    (le_iSup_of_le p (le_iSup_of_le hp (le_iSup_of_le z (le_iSup_of_le hz le_rfl))))
  exact ((div_le_iff₀ hden).mp hh).trans_eq (mul_comm _ _)

end WP.V5.PolynomialCertificate
