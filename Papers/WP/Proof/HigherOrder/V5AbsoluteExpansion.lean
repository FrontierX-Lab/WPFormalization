import Papers.WP.Proof.HigherOrder.V5CanonicalFromMarkedRemainder
import Papers.WP.Proof.HigherOrder.V5UnmarkedVolume
import Papers.WP.Proof.HigherOrder.IntroAbsoluteNumerical
import Papers.WP.Proof.Geometry.Bridge

/-! Exact v5 absolute-volume assembly from the same true marked/profile G1
inputs. The positive cusp branch uses the original coefficient identity;
the unmarked branch uses the genuine one-marking dilaton sum. The geometric
realization remains the original explicit Stage1 external input. This file
neither constructs that realization nor asserts the unfinished G1 producer. -/
noncomputable section
open Set Filter PowerSeries
open scoped Topology
namespace WP.HigherOrder.V5
theorem intro_absolute_numerical_gevrey_one_of_marked_and_profile
    (P : PsiTheory) (σ Cp Bp M : ℝ) (hσ : σ < Real.log 2)
    (hCp : 0 < Cp) (hBp : 0 < Bp) (hM : 0 ≤ M)
    (hprofile : ∀ (g : ℕ) (d : List ℕ), 1 ≤ d.length → Stable g d.length →
      1 ≤ complexity g d.length → ∀ L : ℕ, 1 ≤ L → ∀ Y ∈ Icc (0:ℝ) y₀,
      |profile P g d Y-
        ∑ j ∈ Finset.range L, profileCoefficient P Y d j/(complexity g d.length:ℝ)^j| ≤
        Cp*Bp^L*((d.length:ℝ)+M*L)^L/(complexity g d.length:ℝ)^L*
          Real.exp (σ*(d.sum:ℝ)))
    (Ω : Set ℂ) (f : ℕ → ℂ → ℂ) (C0 B0 c0 H0 : ℝ)
    (hΩ : IsOpen Ω) (hcover : ∀ Y ∈ Icc (0:ℝ) y₀, (Y:ℂ) ∈ Ω)
    (hC0 : 0 < C0) (hB0 : 0 < B0) (hc0 : 0 < c0) (hH0 : 0 < H0)
    (hf : ∀ j, AnalyticOnNhd ℂ (f j) Ω) (hf0 : ∀ z, f 0 z = 1)
    (hrest : ∀ j Y, Y ∈ Icc (0:ℝ) y₀ → f j (Y:ℂ) = (markedCoefficient P 1 j Y:ℂ))
    (hbound : ∀ j z, z ∈ Ω → ‖f j z‖ ≤ C0*B0^j*(j.factorial:ℝ))
    (hmarked : ∀ g K : ℕ, H0 ≤ (complexity g 1:ℝ) → (K:ℝ) ≤ c0*(complexity g 1:ℝ) →
      ∀ Y ∈ Ico (0:ℝ) y₀,
      |Real.pi*markedF P g 1 (XR Y)/markedModel g 1 Y-
        ∑ j ∈ Finset.range (K+1), markedCoefficient P 1 j Y/(complexity g 1:ℝ)^j| ≤
          C0*B0^(K+1)*((K+1).factorial:ℝ)/(complexity g 1:ℝ)^(K+1)):
    ∃C B c:ℝ,0<C ∧ 0<B ∧ 0<c ∧ ∃G:ℕ,0<G ∧
      (∀g:ℕ,G≤g→∀K:ℕ,(K:ℝ)≤c*(2*(g:ℝ)-1)→∀n:ℕ,
        |volumeModel P g n/leadingVolume g n-
          ∑j∈Finset.range (K+1),absoluteCoefficient P j g n/(2*(g:ℝ)-1)^j|≤
            C*B^(K+1)*((K+1).factorial:ℝ)/(2*(g:ℝ)-1)^(K+1)) ∧
      (∀g:ℕ,G≤g→∀j n:ℕ,|absoluteCoefficient P j g n|≤C*B^j*(j.factorial:ℝ)) ∧
      (∃C':ℝ,0<C' ∧ ∀g:ℕ,G≤g→∀n:ℕ,
        |volumeModel P g n/leadingVolume g n-1|≤C'/(g:ℝ)) ∧
      (∃c' a C':ℝ,0<c' ∧ c'≤c ∧ 0<a ∧ 0<C' ∧ ∀g:ℕ,G≤g→∀n:ℕ,
        |volumeModel P g n/leadingVolume g n-
          ∑j∈Finset.range (⌊c'*(2*(g:ℝ)-1)⌋₊+1),
            absoluteCoefficient P j g n/(2*(g:ℝ)-1)^j|≤
              C'*Real.exp (-a*(2*(g:ℝ)-1))):=by
  obtain ⟨Cc,Bc,cc,Hc,hCc,hBc,hcc,hHc,hext,_,_,_,_,hcerr,_⟩ :=
    Analysis.V5.canonical_expansion_gevrey_one_of_marked_remainder P 1 (by norm_num)
      Ω f C0 B0 c0 H0 hΩ hcover hC0 hB0 hc0 hH0 hf hf0 hrest hbound hmarked
  have hm0 : ∀ g K : ℕ, H0 ≤ (complexity g 1:ℝ) → (K:ℝ) ≤ c0*(complexity g 1:ℝ) →
      |Real.pi*markedF P g 1 0/markedModel g 1 0-
        ∑ j ∈ Finset.range (K+1), markedCoefficient P 1 j 0/(complexity g 1:ℝ)^j| ≤
          C0*B0^(K+1)*((K+1).factorial:ℝ)/(complexity g 1:ℝ)^(K+1) := by
    intro g K hg hK
    simpa only [XR_zero] using hmarked g K hg hK 0 ⟨le_rfl,y₀_pos⟩
  obtain ⟨Cu,Bu,cu,hCu,hBu,hcu,Nu,hNu,hunorm,huerr,_⟩ :=
    unmarked_absolute_expansion_gevrey_one_of_profile_and_marked P σ Cp Bp M
      hσ hCp hBp hM hprofile C0 B0 c0 H0 hC0 hB0 hc0 hH0 hm0
  obtain ⟨Ω,AC,hΩ,hcover,ha,hrest,hbound⟩:=hext
  let C:ℝ:=Cu+Cc
  let B:ℝ:=Bu+Bc
  let c:ℝ:=min cu cc
  have hC:0<C:=by dsimp[C];positivity
  have hB:0<B:=by dsimp[B];positivity
  have hc:0<c:=lt_min hcu hcc
  have hCuC:Cu≤C:=by dsimp[C];linarith
  have hCcC:Cc≤C:=by dsimp[C];linarith
  have hBuB:Bu≤B:=by dsimp[B];linarith
  have hBcB:Bc≤B:=by dsimp[B];linarith
  obtain ⟨c',a,H,hc',hc'c,ha0,hH,hopt⟩:=Analysis.V5.gevreyOne_optimal_scalar B c hB hc
  have hscale:=Analysis.complexity_real_tendsto_atTop 1
  obtain ⟨Nc,hNc⟩:=eventually_atTop.1 (hscale.eventually (eventually_ge_atTop Hc))
  obtain ⟨No,hNo⟩:=eventually_atTop.1 (hscale.eventually (eventually_ge_atTop H))
  let G:ℕ:=max Nu (max Nc (max No 2))
  have hG2:2≤G:=by dsimp[G];omega
  have hGNu:Nu≤G:=le_max_left _ _
  have hGNc:Nc≤G:=((le_max_left _ _).trans (le_max_right _ _))
  have hGNo:No≤G:=by dsimp[G];omega
  have herrAll:∀g:ℕ,G≤g→∀K:ℕ,(K:ℝ)≤c*(2*(g:ℝ)-1)→∀n:ℕ,
      |volumeModel P g n/leadingVolume g n-
        ∑j∈Finset.range (K+1),absoluteCoefficient P j g n/(2*(g:ℝ)-1)^j|≤
          C*B^(K+1)*((K+1).factorial:ℝ)/(2*(g:ℝ)-1)^(K+1):=by
    intro g hg K hK n
    have hg2:2≤g:=hG2.trans hg
    have hh:(0:ℝ)<2*(g:ℝ)-1:=by
      have hgR:(2:ℝ)≤g:=by exact_mod_cast hg2
      linarith
    have hco:=complexity_one_cast g (by omega)
    cases n with
    | zero=>
      have hw:(K:ℝ)≤cu*(complexity g 1:ℝ):=by
        rw[hco]
        exact hK.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le)
      have he:=huerr g (hGNu.trans hg) K hw
      simp only[hco] at he
      simp only[absoluteCoefficient,ite_true]
      exact he.trans (Analysis.V5.gevrey_one_majorant_mono Cu Bu C B _ (K+1) hBu.le hC.le hCuC hBuB hh)
    | succ k=>
      have hw:(K:ℝ)≤cc*(complexity g 1:ℝ):=by
        rw[hco]
        exact hK.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hh.le)
      have he:=hcerr g k K (hNc g (hGNc.trans hg)) hw
      dsimp only at he
      rw[←volume_ratio_succ_extraction_ratio P g k (by omega)] at he
      have he':|volumeModel P g (k+1)/leadingVolume g (k+1)-
          ∑j∈Finset.range (K+1),absoluteCoefficient P j g (k+1)/(2*(g:ℝ)-1)^j|≤
          Cc*Bc^(K+1)*((K+1).factorial:ℝ)/(2*(g:ℝ)-1)^(K+1):=by
        simpa only[absoluteCoefficient,show k+1≠0 by omega,ite_false,Nat.add_sub_cancel,hco] using he
      exact he'.trans (Analysis.V5.gevrey_one_majorant_mono Cc Bc C B _ (K+1) hBc.le hC.le hCcC hBcB hh)
  have hnormAll:∀g:ℕ,G≤g→∀j n:ℕ,|absoluteCoefficient P j g n|≤C*B^j*(j.factorial:ℝ):=by
    intro g hg j n
    have hg2:2≤g:=hG2.trans hg
    have hh:(0:ℝ)<2*(g:ℝ)-1:=by
      have hgR:(2:ℝ)≤g:=by exact_mod_cast hg2
      linarith
    cases n with
    | zero=>
      simp only[absoluteCoefficient,ite_true]
      apply (hunorm j).trans
      gcongr
    | succ k=>
      have hY: densityY (2*(k:ℝ)/(2*(g:ℝ)-1))∈Set.Icc (0:ℝ) y₀:=by
        have he:=Analysis.densityY_spec (2*(k:ℝ)/(2*(g:ℝ)-1)) (by positivity)
        exact ⟨he.1.1,he.1.2.le⟩
      have he:=hbound j (densityY (2*(k:ℝ)/(2*(g:ℝ)-1))) (hcover _ hY)
      rw[hrest j _ hY,Complex.norm_real,Real.norm_eq_abs] at he
      simp only[absoluteCoefficient,show k+1≠0 by omega,ite_false,Nat.add_sub_cancel]
      apply he.trans
      gcongr
  refine ⟨C,B,c,hC,hB,hc,G,by omega,herrAll,hnormAll,⟨C*B,mul_pos hC hB,?_⟩,⟨c',a,C,hc',hc'c,ha0,hC,?_⟩⟩
  · intro g hg n
    have hg2:2≤g:=hG2.trans hg
    have hgR:(2:ℝ)≤g:=by exact_mod_cast hg2
    have hh:0<2*(g:ℝ)-1:=by linarith
    have he:=herrAll g hg 0 (by simp only[Nat.cast_zero];positivity) n
    simp only[Finset.sum_range_one,absoluteCoefficient_zero,pow_zero,div_one,Nat.zero_add,
      Nat.factorial_one,Nat.cast_one,mul_one,pow_one] at he
    exact he.trans (div_le_div_of_nonneg_left (mul_pos hC hB).le (by linarith) (by linarith))
  · intro g hg n
    have hco:=complexity_one_cast g (by have :=hG2.trans hg;omega)
    let h:ℝ:=2*(g:ℝ)-1
    let K:ℕ:=⌊c'*h⌋₊
    have hh : 0 < h := hH.trans_le (by
      have he := hNo g (hGNo.trans hg)
      simpa only [hco] using he)
    have hw:(K:ℝ)≤c*h:=
      (Nat.floor_le (mul_nonneg hc'.le hh.le)).trans
        (mul_le_mul_of_nonneg_right hc'c hh.le)
    have he:=herrAll g hg K hw n
    have ht:=hopt h (by have hh:=hNo g (hGNo.trans hg);simpa only[hco] using hh)
    change B^(K+1)*((K+1).factorial:ℝ)/h^(K+1)≤Real.exp (-a*h) at ht
    apply he.trans
    convert mul_le_mul_of_nonneg_left ht hC.le using 1; ring

theorem intro_absolute_gevrey_one_of_marked_and_profile
    (P : PsiTheory) (σ Cp Bp M : ℝ) (hσ : σ < Real.log 2)
    (hCp : 0 < Cp) (hBp : 0 < Bp) (hM : 0 ≤ M)
    (hprofile : ∀ (g : ℕ) (d : List ℕ), 1 ≤ d.length → Stable g d.length →
      1 ≤ complexity g d.length → ∀ L : ℕ, 1 ≤ L → ∀ Y ∈ Icc (0:ℝ) y₀,
      |profile P g d Y-
        ∑ j ∈ Finset.range L, profileCoefficient P Y d j/(complexity g d.length:ℝ)^j| ≤
        Cp*Bp^L*((d.length:ℝ)+M*L)^L/(complexity g d.length:ℝ)^L*
          Real.exp (σ*(d.sum:ℝ)))
    (Ω : Set ℂ) (f : ℕ → ℂ → ℂ) (C0 B0 c0 H0 : ℝ)
    (hΩ : IsOpen Ω) (hcover : ∀ Y ∈ Icc (0:ℝ) y₀, (Y:ℂ) ∈ Ω)
    (hC0 : 0 < C0) (hB0 : 0 < B0) (hc0 : 0 < c0) (hH0 : 0 < H0)
    (hf : ∀ j, AnalyticOnNhd ℂ (f j) Ω) (hf0 : ∀ z, f 0 z = 1)
    (hrest : ∀ j Y, Y ∈ Icc (0:ℝ) y₀ → f j (Y:ℂ) = (markedCoefficient P 1 j Y:ℂ))
    (hbound : ∀ j z, z ∈ Ω → ‖f j z‖ ≤ C0*B0^j*(j.factorial:ℝ))
    (hmarked : ∀ g K : ℕ, H0 ≤ (complexity g 1:ℝ) → (K:ℝ) ≤ c0*(complexity g 1:ℝ) →
      ∀ Y ∈ Ico (0:ℝ) y₀,
      |Real.pi*markedF P g 1 (XR Y)/markedModel g 1 Y-
        ∑ j ∈ Finset.range (K+1), markedCoefficient P 1 j Y/(complexity g 1:ℝ)^j| ≤
          C0*B0^(K+1)*((K+1).factorial:ℝ)/(complexity g 1:ℝ)^(K+1))
    (G : External.WeilPeterssonGeometry P) :
    ∃ C B c : ℝ, 0 < C ∧ 0 < B ∧ 0 < c ∧ ∃ g₀ : ℕ, 0 < g₀ ∧
      (∀ (g : ℕ), g₀ ≤ g → ∀ (K : ℕ),
        (K : ℝ) ≤ c*(2*(g : ℝ)-1) → ∀ n : ℕ,
        |External.cuspVolume G g n/leadingVolume g n -
          ∑ j ∈ Finset.range (K+1), absoluteCoefficient P j g n/(2*(g : ℝ)-1)^j| ≤
          C*B^(K+1)*((K+1).factorial : ℝ)/(2*(g : ℝ)-1)^(K+1)) ∧
      (∀ (g : ℕ), g₀ ≤ g → ∀ j n : ℕ,
        |absoluteCoefficient P j g n| ≤ C*B^j*(j.factorial : ℝ)) ∧
      (∃ C' : ℝ, 0 < C' ∧ ∀ (g : ℕ), g₀ ≤ g → ∀ n : ℕ,
        |External.cuspVolume G g n/leadingVolume g n-1| ≤ C'/(g : ℝ)) ∧
      (∃ c' a C' : ℝ, 0 < c' ∧ c' ≤ c ∧ 0 < a ∧ 0 < C' ∧
        ∀ (g : ℕ), g₀ ≤ g → ∀ n : ℕ,
          |External.cuspVolume G g n/leadingVolume g n -
            ∑ j ∈ Finset.range (⌊c'*(2*(g : ℝ)-1)⌋₊+1),
              absoluteCoefficient P j g n/(2*(g : ℝ)-1)^j| ≤
                C'*Real.exp (-a*(2*(g : ℝ)-1))) := by
  obtain ⟨C,B,c,hC,hB,hc,N,hN,herr,hnorm,⟨D,hD,hfirst⟩,
    ⟨c',a,D',hc',hc'c,ha,hD',hopt⟩⟩:=intro_absolute_numerical_gevrey_one_of_marked_and_profile P σ Cp Bp M hσ hCp hBp hM hprofile Ω f C0 B0 c0 H0 hΩ hcover hC0 hB0 hc0 hH0 hf hf0 hrest hbound hmarked
  let N':ℕ:=max N 2
  refine ⟨C,B,c,hC,hB,hc,N',by dsimp[N'];omega,?_,?_,⟨D,hD,?_⟩,
    ⟨c',a,D',hc',hc'c,ha,hD',?_⟩⟩
  · intro g hg K hK n
    have hgN:N≤g:=(le_max_left _ _).trans hg
    have hg2:2≤g:=(le_max_right _ _).trans hg
    rw[Geometry.cuspVolume_eq_volumeModel P G g n (by unfold Stable;omega)]
    exact herr g hgN K hK n
  · intro g hg j n
    exact hnorm g ((le_max_left _ _).trans hg) j n
  · intro g hg n
    have hgN:N≤g:=(le_max_left _ _).trans hg
    have hg2:2≤g:=(le_max_right _ _).trans hg
    rw[Geometry.cuspVolume_eq_volumeModel P G g n (by unfold Stable;omega)]
    exact hfirst g hgN n
  · intro g hg n
    have hgN:N≤g:=(le_max_left _ _).trans hg
    have hg2:2≤g:=(le_max_right _ _).trans hg
    rw[Geometry.cuspVolume_eq_volumeModel P G g n (by unfold Stable;omega)]
    exact hopt g hgN n

end WP.HigherOrder.V5
