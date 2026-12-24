import Papers.WP.Proof.HigherOrder.V5PolynomialCertificate.Suprema

/-! Finiteness transfers from a proved large polynomial scale to every
natural scale. This prevents the construction of the actual suprema from
restricting the source's subsequently fixed admissible M. -/
set_option maxHeartbeats 3000000
noncomputable section
namespace WP.V5.PolynomialCertificate
open Set WP.HigherOrder WP.V5.Task2.HigherOrder
open WP.V5.Task2.HigherOrder.Remaining

theorem scalar_weight_scale_transfer (M N j p : ℕ) (hp : 1 ≤ p) :
    scalarOrderWeight (N : ℝ) j p ≤
      (1+(N : ℝ)*j)*scalarOrderWeight (M : ℝ) j p := by
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hMj : (0 : ℝ) ≤ (M : ℝ)*j := by positivity
  have hNj : (0 : ℝ) ≤ (N : ℝ)*j := by positivity
  have hW : 1 ≤ scalarOrderWeight (M : ℝ) j p := by
    unfold scalarOrderWeight
    linarith
  have h := mul_le_mul_of_nonneg_left hW hNj
  unfold scalarOrderWeight at hW h ⊢
  nlinarith

theorem profile_weight_scale_transfer (M N j : ℕ) (d : List ℕ)
    (hd : 1 ≤ d.length) :
    profileOrderWeight (N : ℝ) j d ≤
      (1+(N : ℝ)*j)*profileOrderWeight (M : ℝ) j d := by
  have hpR : (1 : ℝ) ≤ d.length := by exact_mod_cast hd
  have hMj : (0 : ℝ) ≤ (M : ℝ)*j := by positivity
  have hNj : (0 : ℝ) ≤ (N : ℝ)*j := by positivity
  have hW : 1 ≤ profileOrderWeight (M : ℝ) j d := by
    unfold profileOrderWeight
    linarith [Nat.cast_nonneg (α:=ℝ) d.sum]
  have h := mul_le_mul_of_nonneg_left hW hNj
  unfold profileOrderWeight at hW h ⊢
  nlinarith [Nat.cast_nonneg (α:=ℝ) d.sum]

theorem normalized_bound_scale_transfer (x w W K c : ℝ) (k : ℕ)
    (hw : 0 < w) (hW : 0 ≤ W) (hc : 0 ≤ c)
    (hscale : W ≤ K*w) (hx : x ≤ W^k*c) : x/w^k ≤ K^k*c := by
  apply (div_le_iff₀ (pow_pos hw k)).mpr
  calc
    _ ≤ W^k*c := hx
    _ ≤ (K*w)^k*c := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hW hscale k) hc
    _ = _ := by rw [mul_pow]; ring

theorem reference_suprema_finite_every_scale (P : PsiTheory) :
    ∀ M : ℕ, ∀ row j, rawCoefficientSup P kernelReferenceDomain M j row ≠ ⊤ := by
  obtain ⟨M0, _hM0, hfinite⟩ := reference_suprema_finite_at_large_scale P
  let N : ℕ := ⌈M0⌉₊
  have hN : M0 ≤ (N : ℝ) := Nat.le_ceil _
  let a := coefficientSupSeries P kernelReferenceDomain N
  have ha : RepresentsCoefficientSup P kernelReferenceDomain N a :=
    coefficientSupSeries_represents P _ N (hfinite N hN)
  intro M row j
  let K := 1+(N : ℝ)*j
  have hprof (d : List ℕ) (hd : 1 ≤ d.length) (z : ℂ)
      (hz : z ∈ kernelReferenceDomain) :
      ‖ComplexCanonical.profileCoefficient P kernelReferenceRoot z d j‖ /
        profileOrderWeight (M : ℝ) j d^(2*j) ≤ K^(2*j)*PowerSeries.coeff j (a .profile) := by
    apply normalized_bound_scale_transfer _ _ _ K _ (2*j)
      (by
        have : (0 : ℝ) < d.length := by exact_mod_cast (by omega : 0 < d.length)
        unfold profileOrderWeight
        positivity)
      (by unfold profileOrderWeight; positivity) (ha .profile j).2.1
      (profile_weight_scale_transfer M N j d hd)
      (profile_norm_le_representative P _ N a ha j d hd z hz)
  have hcusp (p : ℕ) (hp : 1 ≤ p) (z : ℂ)
      (hz : z ∈ kernelReferenceDomain) :
      ‖ComplexCanonical.cuspCoefficient P kernelReferenceRoot z p j‖ /
        scalarOrderWeight (M : ℝ) j p^(2*j) ≤ K^(2*j)*PowerSeries.coeff j (a .cusp) := by
    apply normalized_bound_scale_transfer _ _ _ K _ (2*j)
      (by
        have : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
        unfold scalarOrderWeight
        positivity)
      (by unfold scalarOrderWeight; positivity) (ha .cusp j).2.1
      (scalar_weight_scale_transfer M N j p hp)
      (cusp_norm_le_representative P _ N a ha j p hp z hz)
  have hgenus (p : ℕ) (hp : 2 ≤ p) (z : ℂ)
      (hz : z ∈ kernelReferenceDomain) :
      ‖ComplexCanonical.genusCoefficient P kernelReferenceRoot z p j‖ /
        scalarOrderWeight (M : ℝ) j p^(2*j) ≤ K^(2*j)*PowerSeries.coeff j (a .genus) := by
    apply normalized_bound_scale_transfer _ _ _ K _ (2*j)
      (by
        have : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
        unfold scalarOrderWeight
        positivity)
      (by unfold scalarOrderWeight; positivity) (ha .genus j).2.1
      (scalar_weight_scale_transfer M N j p (by omega))
      (genus_norm_le_representative P _ N a ha j p hp z hz)
  have hdescent (z : ℂ) (hz : z ∈ kernelReferenceDomain) :
      ‖ComplexCanonical.genusCoefficient P kernelReferenceRoot z 1 j‖ /
        scalarOrderWeight (M : ℝ) j 1^(2*j) ≤ K^(2*j)*PowerSeries.coeff j (a .descent) := by
    have hden : 0 < scalarOrderWeight (N : ℝ) j 1^(2*j) := by
      unfold scalarOrderWeight
      positivity
    have hpoint : ENNReal.ofReal
        (‖ComplexCanonical.genusCoefficient P kernelReferenceRoot z 1 j‖ /
          scalarOrderWeight (N : ℝ) j 1^(2*j)) ≤ rawCoefficientSup P kernelReferenceDomain N j .descent :=
      le_iSup_of_le z (le_iSup_of_le hz le_rfl)
    have hh := ENNReal.toReal_mono (ha .descent j).1 hpoint
    rw [← (ha .descent j).2.2, ENNReal.toReal_ofReal (ha .descent j).2.1,
      ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) hden.le)] at hh
    have hx := ((div_le_iff₀ hden).mp hh).trans_eq (mul_comm _ _)
    exact normalized_bound_scale_transfer _ _ _ K _ (2*j)
      (by unfold scalarOrderWeight; positivity)
      (by unfold scalarOrderWeight; positivity) (ha .descent j).2.1
      (scalar_weight_scale_transfer M N j 1 le_rfl) hx
  cases row with
  | profile =>
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    exact iSup_le fun d => iSup_le fun hd => iSup_le fun z => iSup_le fun hz =>
      ENNReal.ofReal_le_ofReal (hprof d hd z hz)
  | cusp =>
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    exact iSup_le fun p => iSup_le fun hp => iSup_le fun z => iSup_le fun hz =>
      ENNReal.ofReal_le_ofReal (hcusp p hp z hz)
  | genus =>
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    exact iSup_le fun p => iSup_le fun hp => iSup_le fun z => iSup_le fun hz =>
      ENNReal.ofReal_le_ofReal (hgenus p hp z hz)
  | descent =>
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    exact iSup_le fun z => iSup_le fun hz => ENNReal.ofReal_le_ofReal (hdescent z hz)

end WP.V5.PolynomialCertificate
