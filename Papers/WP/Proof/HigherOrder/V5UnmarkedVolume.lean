import Papers.WP.Proof.HigherOrder.V5UnmarkedCuspGevreyOne
import Papers.WP.Proof.HigherOrder.EndpointInsertionMatching
import Papers.WP.Proof.Volumes.UnmarkedVolumeIdentity
import Papers.WP.Proof.Marked.LogGrowth

/-! The same original unmarked volume and canonicalUnmarkedSeries satisfy
G1 estimates by the actual one-marking dilaton identity and the two exact
other factors in Eq.11.7. Inputs are the true profile/marked hierarchy
remainders, not an unmarked-volume or absolute-volume estimate. -/
noncomputable section
open Set Filter PowerSeries
open scoped Topology
namespace WP.HigherOrder.V5
lemma unmarked_volume_gevrey_one_sequence_of_profile_and_marked
    (P : PsiTheory) (σ Cp Bp M : ℝ) (hσ : σ < Real.log 2)
    (hCp : 0 < Cp) (hBp : 0 < Bp) (hM : 0 ≤ M)
    (hprofile : ∀ (g : ℕ) (d : List ℕ), 1 ≤ d.length → Stable g d.length →
      1 ≤ complexity g d.length → ∀ L : ℕ, 1 ≤ L → ∀ Y ∈ Icc (0:ℝ) y₀,
      |profile P g d Y-
        ∑ j ∈ Finset.range L, profileCoefficient P Y d j/(complexity g d.length:ℝ)^j| ≤
        Cp*Bp^L*((d.length:ℝ)+M*L)^L/(complexity g d.length:ℝ)^L*
          Real.exp (σ*(d.sum:ℝ)))
    (Cm Bm cm Hm : ℝ) (hCm : 0 < Cm) (hBm : 0 < Bm) (hcm : 0 < cm) (hHm : 0 < Hm)
    (hmarked : ∀ g K : ℕ, Hm ≤ (complexity g 1:ℝ) → (K:ℝ) ≤ cm*(complexity g 1:ℝ) →
      |Real.pi*markedF P g 1 0/markedModel g 1 0-
        ∑ j ∈ Finset.range (K+1), markedCoefficient P 1 j 0/(complexity g 1:ℝ)^j| ≤
          Cm*Bm^(K+1)*((K+1).factorial:ℝ)/(complexity g 1:ℝ)^(K+1)) :
    Analysis.GevreyOneSequence (fun g => (complexity g 1:ℝ))
      (fun g => volumeModel P g 0/leadingVolume g 0) (canonicalUnmarkedSeries P) := by
  have hs := Analysis.complexity_real_tendsto_atTop 1
  have hCusp := unmarked_cusp_shifted_gevrey_one_sequence_of_profile
    P σ Cp Bp M hσ hCp hBp hM hprofile
  have hMarked : Analysis.GevreyOneSequence (fun g => (complexity g 1:ℝ))
      (fun g => volumeModel P g 1/leadingVolume g 1)
      (PowerSeries.mk (fun j => markedCoefficient P 1 j 0)) := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hs.eventually (eventually_ge_atTop Hm))
    refine ⟨Cm,Bm,cm,max N 2,hCm,hBm,hcm,?_⟩
    intro g hg
    have hh : Hm ≤ (complexity g 1:ℝ) := hN g ((le_max_left _ _).trans hg)
    refine ⟨hHm.trans_le hh,?_⟩
    intro K hK
    dsimp only at hK ⊢
    rw [volume_one_over_leading P g ((le_max_right _ _).trans hg)]
    simpa only [Analysis.inversePowerTruncation,PowerSeries.coeff_mk] using hmarked g K hh hK
  have hSqrt : Analysis.GevreyOneSequence (fun g => (complexity g 1:ℝ))
      (fun g => Real.sqrt (1+1/(complexity g 1:ℝ))) (binomial (1/2)) := by
    have hG1 := Analysis.GevreyOneSequence.of_real _ hs _ _ (endpointInsertionFactor_gevrey 1)
    have hf : endpointInsertion 1 = binomial (1/2) := by simp [endpointInsertion]
    have hfunc : (fun g : ℕ => endpointInsertionFactor (complexity g 1:ℝ) 1) =
        (fun g : ℕ => Real.sqrt (1+1/(complexity g 1:ℝ))) := by
      funext g
      simp [endpointInsertionFactor]
    rw [hf,hfunc] at hG1
    exact hG1
  have h1 := Analysis.GevreyOneSequence.mul _ _ _ hs _ _ hSqrt hCusp
  have h2 := Analysis.GevreyOneSequence.mul _ _ _ hs _ _ h1 hMarked
  change Analysis.GevreyOneSequence _
    (fun g => Real.sqrt (1+1/(complexity g 1:ℝ))*cuspCorrection P g 0 0*
      (volumeModel P g 1/leadingVolume g 1)) (canonicalUnmarkedSeries P) at h2
  apply Analysis.GevreyOneSequence.congr _ _ _ _ h2
  filter_upwards [eventually_ge_atTop 2] with g hg
  have hc : (complexity g 1:ℝ) = 2*(g:ℝ)-1 := by
    unfold complexity
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  simpa only [hc] using (volume_ratio_unmarked_product P g hg).symm

lemma unmarked_absolute_expansion_gevrey_one_of_profile_and_marked
    (P : PsiTheory) (σ Cp Bp M : ℝ) (hσ : σ < Real.log 2)
    (hCp : 0 < Cp) (hBp : 0 < Bp) (hM : 0 ≤ M)
    (hprofile : ∀ (g : ℕ) (d : List ℕ), 1 ≤ d.length → Stable g d.length →
      1 ≤ complexity g d.length → ∀ L : ℕ, 1 ≤ L → ∀ Y ∈ Icc (0:ℝ) y₀,
      |profile P g d Y-
        ∑ j ∈ Finset.range L, profileCoefficient P Y d j/(complexity g d.length:ℝ)^j| ≤
        Cp*Bp^L*((d.length:ℝ)+M*L)^L/(complexity g d.length:ℝ)^L*
          Real.exp (σ*(d.sum:ℝ)))
    (Cm Bm cm Hm : ℝ) (hCm : 0 < Cm) (hBm : 0 < Bm) (hcm : 0 < cm) (hHm : 0 < Hm)
    (hmarked : ∀ g K : ℕ, Hm ≤ (complexity g 1:ℝ) → (K:ℝ) ≤ cm*(complexity g 1:ℝ) →
      |Real.pi*markedF P g 1 0/markedModel g 1 0-
        ∑ j ∈ Finset.range (K+1), markedCoefficient P 1 j 0/(complexity g 1:ℝ)^j| ≤
          Cm*Bm^(K+1)*((K+1).factorial:ℝ)/(complexity g 1:ℝ)^(K+1)):
    ∃C B c:ℝ,0<C ∧ 0<B ∧ 0<c ∧ ∃G:ℕ,0<G ∧
      (∀j:ℕ,|unmarkedCoefficient P j|≤C*B^j*(j.factorial:ℝ)) ∧
      (∀g:ℕ,G≤g→∀K:ℕ,(K:ℝ)≤c*(complexity g 1:ℝ)→
        |volumeModel P g 0/leadingVolume g 0-
          ∑j∈Finset.range (K+1),unmarkedCoefficient P j/(complexity g 1:ℝ)^j|≤
            C*B^(K+1)*((K+1).factorial:ℝ)/(complexity g 1:ℝ)^(K+1)) ∧
      (∃c' a:ℝ,0<c' ∧ c'≤c ∧ 0<a ∧ ∀g:ℕ,G≤g→
        |volumeModel P g 0/leadingVolume g 0-
          ∑j∈Finset.range (⌊c'*(complexity g 1:ℝ)⌋₊+1),
            unmarkedCoefficient P j/(complexity g 1:ℝ)^j|≤
              C*Real.exp (-a*(complexity g 1:ℝ))):=by
  have hF:=unmarked_volume_gevrey_one_sequence_of_profile_and_marked P σ Cp Bp M hσ hCp hBp hM hprofile Cm Bm cm Hm hCm hBm hcm hHm hmarked
  have hs:=Analysis.complexity_real_tendsto_atTop 1
  obtain ⟨Cf,Bf,hCf,hBf,hcoeff⟩:=Analysis.GevreyOneSequence.coeff_bound _ _ hs _ hF
  obtain ⟨Ce,Be,c,N,hCe,hBe,hc,herr⟩:=hF
  let C:ℝ:=Cf+Ce
  let B:ℝ:=Bf+Be
  have hC:0<C:=by dsimp[C];positivity
  have hB:0<B:=by dsimp[B];positivity
  have hCfC:Cf≤C:=by dsimp[C];linarith
  have hCeC:Ce≤C:=by dsimp[C];linarith
  have hBfB:Bf≤B:=by dsimp[B];linarith
  have hBeB:Be≤B:=by dsimp[B];linarith
  have hcoeffAll:∀j:ℕ,|unmarkedCoefficient P j|≤C*B^j*(j.factorial:ℝ):=by
    intro j
    apply (hcoeff j).trans
    change Cf*Bf^j*(j.factorial:ℝ)≤_
    gcongr
  have herrAll:∀g:ℕ,N≤g→∀K:ℕ,(K:ℝ)≤c*(complexity g 1:ℝ)→
      |volumeModel P g 0/leadingVolume g 0-
        ∑j∈Finset.range (K+1),unmarkedCoefficient P j/(complexity g 1:ℝ)^j|≤
          C*B^(K+1)*((K+1).factorial:ℝ)/(complexity g 1:ℝ)^(K+1):=by
    intro g hg K hK
    have he:=(herr g hg).2 K hK
    change |volumeModel P g 0/leadingVolume g 0-
      ∑j∈Finset.range (K+1),unmarkedCoefficient P j/(complexity g 1:ℝ)^j|≤_ at he
    apply he.trans
    gcongr
  obtain ⟨c',a,H,hc',hc'c,ha,hH,hopt⟩:=Analysis.V5.gevreyOne_optimal_scalar B c hB hc
  obtain ⟨N₁,hN₁⟩:=eventually_atTop.1 (hs.eventually (eventually_ge_atTop H))
  let G:ℕ:=max N (max N₁ 2)
  refine ⟨C,B,c,hC,hB,hc,G,by dsimp[G];omega,hcoeffAll,
    fun g hg=>herrAll g ((le_max_left _ _).trans hg),c',a,hc',hc'c,ha,?_⟩
  intro g hg
  have hgN:N≤g:=(le_max_left _ _).trans hg
  have hg₁:N₁≤g:=((le_max_left _ _).trans (le_max_right _ _)).trans hg
  let h:ℝ:=complexity g 1
  let K:ℕ:=⌊c'*h⌋₊
  have hh : 0 < h := hH.trans_le (hN₁ g hg₁)
  have hK:(K:ℝ)≤c*h:=
    (Nat.floor_le (mul_nonneg hc'.le hh.le)).trans
      (mul_le_mul_of_nonneg_right hc'c hh.le)
  have he:=herrAll g hgN K hK
  have ht:=hopt h (hN₁ g hg₁)
  change B^(K+1)*((K+1).factorial:ℝ)/h^(K+1)≤Real.exp (-a*h) at ht
  apply he.trans
  convert mul_le_mul_of_nonneg_left ht hC.le using 1; ring

end WP.HigherOrder.V5
