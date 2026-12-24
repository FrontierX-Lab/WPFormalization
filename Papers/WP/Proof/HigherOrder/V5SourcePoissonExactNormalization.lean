import Papers.WP.Proof.HigherOrder.V5SourcePoissonLeadingAmplitude
import Papers.WP.Proof.HigherOrder.V5GivenSourcePoissonCoefficient

set_option maxHeartbeats 3600000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

/-- Exact normalization on the whole selected physical parameter interval,
including the zero cusp coefficient, for this same native finite model. -/
lemma source_poisson_exact_normalization (P : PsiTheory) (p : ℕ)
    (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc Yc xν Qν : ℂ → ℂ)
    (Z : ℂ × ℂ → ℂ) (Cfe Bfe R rsrc ν0 κ : ℝ)
    (hfamily : MarkedGevreyOneFamily P p Ω L Cfe Bfe)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc)
    (hOrd : OrdinaryOriginPhaseData p S Bc xν Qν Z R rsrc)
    (hν0R : ν0 < R)
    (hTrace : ∀ ν ∈ Icc (0:ℝ) ν0,xν (ν:ℂ)=(XR (densityY (2*ν)):ℂ))
    (hLead0 : poissonLeadingAmplitude P p Bc L Z 0=1)
    (g k : ℕ) (hh : 0 < (complexity g p:ℝ))
    (hν : (k:ℝ)/(complexity g p:ℝ) ≤ ν0) :
    WP.coeff (sourceFiniteModel g p L S Bc Yc κ) k/(extractionQ g p k:ℂ)=
      poissonFamilyOperator (fun s=>originPoissonAmplitude P p s Bc L Z)
        ⌊κ*(complexity g p:ℝ)⌋₊ (complexity g p:ℝ) k/
          poissonLeadingAmplitude P p Bc L Z ((k:ℝ)/(complexity g p:ℝ)) := by
  let h : ℝ := complexity g p
  let ν : ℝ := (k:ℝ)/h
  let J : ℕ := ⌊κ*h⌋₊
  let f : ℕ → ℂ × ℂ → ℂ := fun s=>originPoissonAmplitude P p s Bc L Z
  have hs : Stable g p := by
    have hn : 0 < complexity g p := by exact_mod_cast hh
    unfold Stable complexity at *
    omega
  have hM : markedModel g p 0 ≠ 0 :=
    (markedModel_pos_parameter g p hs 0 ⟨le_rfl,y₀_pos⟩).ne'
  have hc := given_source_poisson_coefficient P p Ω U L S Bc Yc xν Qν Z
    Cfe Bfe R rsrc hfamily hsource hOrd g k κ hh (hν.trans_lt hν0R)
  have hcNorm : WP.coeff (normalizedFiniteMarkedModel P g p S Bc L J) k=
      Complex.exp ((h:ℂ)*(S (xν ((k:ℂ)/(h:ℂ)))-(k:ℂ)/(h:ℂ)+
        ((k:ℂ)/(h:ℂ))*Complex.log (Qν ((k:ℂ)/(h:ℂ)))))*
          (h:ℂ)^k/(k.factorial:ℂ)*poissonFamilyOperator f J h k := by
    rw [source_finite_model_normalized_coefficient P g p k Ω U L S Bc Yc κ hsource] at hc
    apply mul_left_cancel₀ (show (markedModel g p 0/Real.pi:ℂ)≠0 from
      div_ne_zero (by exact_mod_cast hM) (by exact_mod_cast Real.pi_ne_zero))
    convert hc using 1
    simp only [h,J,f,Complex.ofReal_div,Complex.ofReal_natCast]
    ring
  have hNorm : WP.coeff (normalizedFiniteMarkedModel P g p S Bc L J) k/
      ((Real.pi*extractionQ g p k/markedModel g p 0:ℝ):ℂ)=
      poissonFamilyOperator f J h k/poissonFamilyCoefficient f 0 (ν:ℂ) := by
    by_cases hk : k=0
    · subst k
      simpa only [ν,Nat.cast_zero,zero_div,Complex.ofReal_zero] using
        originPoisson_exact_normalized_coefficient_zero P g p J S Bc L f xν Qν hh
          hOrd.2.2.2.2.2.2.2.2.2.1 hOrd.2.2.2.2.2.2.2.2.2.2.2.2.1
          (by simpa only [poissonFamilyCoefficient_zero,f,poissonLeadingAmplitude] using hLead0)
          (by simpa only [Nat.cast_zero] using hcNorm)
    have hνp : 0 < ν := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hk) hh
    have hx := (physicalDensitySaddle_spec ν hνp).1
    have hT := hTrace ν ⟨hνp.le,hν⟩
    have hn : ‖(ν:ℂ)‖ < R := by
      rw [Complex.norm_of_nonneg hνp.le]
      exact hν.trans_lt hν0R
    have haxes := hOrd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (ν:ℂ) hn
    apply originPoisson_exact_normalized_coefficient_positive P g p k J S Bc L f xν Qν hh hk hcNorm
    · change S (xν (ν:ℂ))=(extractionS (XR (densityY (2*ν))):ℂ)
      rw [hT]
      exact (hsource.2.2.2.2.2.2.2.2.2.2.2.2 _ ⟨hx.1.le,hx.2⟩).1
    · change Qν (ν:ℂ)=((ν/XR (densityY (2*ν)):ℝ):ℂ)
      have hQ : Qν (ν:ℂ)=(ν:ℂ)/(XR (densityY (2*ν)):ℂ) := by
        rw [haxes.2.1]
        apply (eq_div_iff (show (XR (densityY (2*ν)):ℂ)≠0 from by exact_mod_cast hx.1.ne')).2
        rw [mul_comm,←hT]
        exact haxes.1
      simpa only [Complex.ofReal_div] using hQ
    · exact source_poisson_leading_amplitude_full P p Ω U L S Bc Yc xν Qν Z
        Cfe Bfe R rsrc ν0 hfamily hsource hOrd hν0R hTrace ν ⟨hνp,hν⟩
  simp only [←Complex.ofReal_div]
  change _=poissonFamilyOperator f J h k/poissonLeadingAmplitude P p Bc L Z (ν:ℂ)
  rw [source_finite_model_normalized_coefficient P g p k Ω U L S Bc Yc κ hsource]
  change (markedModel g p 0/Real.pi:ℂ)*WP.coeff (normalizedFiniteMarkedModel P g p S Bc L J) k/_=_
  rw [poissonFamilyCoefficient_zero] at hNorm
  change _=poissonFamilyOperator f J h k/poissonLeadingAmplitude P p Bc L Z (ν:ℂ) at hNorm
  rw [←hNorm]
  push_cast
  field_simp

end WP.HigherOrder.V5
