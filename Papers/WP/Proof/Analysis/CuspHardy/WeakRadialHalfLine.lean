import Papers.WP.Proof.Analysis.CuspHardy.WeakRadialRepresentative

/-! The consistent half-line representative and the original weak cusp bound. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.CuspHardy

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- Finite original radial representatives agree on their common interval,
including their trace at zero. Their common derivative and the single trace
therefore give the original Hardy estimate on the whole physical half-line. -/
theorem weak_radial_halfline_cusp_hardy (b : ℝ) (hb : 0 < b) (f d : ℝ → ℝ)
    (hd : MemLp d 2 (volume.restrict (Ioi 0)))
    (hLocal : ∀ n : ℕ, ∃ F : ℝ → ℝ,
      AbsolutelyContinuousOnInterval F 0 ((n : ℝ)+1) ∧
      F =ᵐ[volume.restrict (Ioc 0 ((n : ℝ)+1))] f ∧
      deriv F =ᵐ[volume.restrict (Ioc 0 ((n : ℝ)+1))] d) :
    ∃ F : ℝ → ℝ, (∀ R : ℝ, 0 ≤ R → AbsolutelyContinuousOnInterval F 0 R) ∧
      F =ᵐ[volume.restrict (Ioi 0)] f ∧ deriv F =ᵐ[volume.restrict (Ioi 0)] d ∧
      IntegrableOn (massDensity b f) (Ioi 0) ∧
      (∫ u in Ioi 0, massDensity b f u) ≤ 2*b*(F 0)^2+8*(∫ u in Ioi 0, (d u)^2) := by
  choose F hF hRep hDeriv using hLocal
  let u (n : ℕ) : ℝ := (n : ℝ)+1
  have hu (n : ℕ) : 0 ≤ u n := by dsimp [u]; positivity
  have hInt (R : ℝ) (hR : 0 ≤ R) : IntervalIntegrable d volume 0 R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
    exact (hd.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)).integrable (by norm_num)
  let P (x : ℝ) := ∫ t in (0 : ℝ)..x, d t
  have hValue (n : ℕ) (x : ℝ) (hx : x ∈ Icc 0 (u n)) : F n x = F n 0+P x := by
    have hsub : uIcc 0 x ⊆ uIcc 0 (u n) := by
      rw [uIcc_of_le hx.1,uIcc_of_le (hu n)]
      exact Icc_subset_Icc le_rfl hx.2
    have he := ((hF n).mono hsub).integral_deriv_eq_sub
    have hde : deriv (F n) =ᵐ[volume.restrict (Ioc 0 x)] d :=
      ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl hx.2) (hDeriv n)
    rw [intervalIntegral.integral_of_le hx.1,integral_congr_ae hde,
      ← intervalIntegral.integral_of_le hx.1] at he
    change P x = F n x-F n 0 at he
    linarith
  have hSameTrace (n : ℕ) : F n 0 = F 0 0 := by
    let μ : Measure ℝ := volume.restrict (Ioc 0 (u 0))
    have hμ : μ univ ≠ 0 := by simp [μ,u,Real.volume_Ioc]
    let : NeZero μ := ⟨fun he => hμ (by simp [he])⟩
    have hle : u 0 ≤ u n := by
      simpa [u] using add_le_add_right (Nat.cast_nonneg (R := ℝ) n) (1 : ℝ)
    have hn : F n =ᵐ[μ] f :=
      ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl hle) (hRep n)
    have hEq := hn.trans (hRep 0).symm
    obtain ⟨x,heq,hx⟩ := (hEq.and (ae_restrict_mem (μ := volume) measurableSet_Ioc)).exists
    rw [hValue n x ⟨hx.1.le,hx.2.trans hle⟩,hValue 0 x ⟨hx.1.le,hx.2⟩] at heq
    linarith
  let G : ℝ → ℝ := fun x => F 0 0+P x
  have hG (R : ℝ) (hR : 0 ≤ R) : AbsolutelyContinuousOnInterval G 0 R := by
    have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => F 0 0) 0 R :=
      (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => F 0 0) (uIcc 0 R)).absolutelyContinuousOnInterval
    exact hc.fun_add ((hInt R hR).absolutelyContinuousOnInterval_intervalIntegral (by simp [hR]))
  have hCover : (⋃ n, Ioc 0 (u n)) = Ioi 0 := by
    ext x
    simp only [mem_iUnion,mem_Ioc,mem_Ioi]
    refine ⟨fun ⟨_,hx,_⟩ => hx, fun hx => ?_⟩
    obtain ⟨n,hn⟩ := exists_nat_gt x
    exact ⟨n,hx,hn.le.trans (le_add_of_nonneg_right zero_le_one)⟩
  have hg : G =ᵐ[volume.restrict (Ioi 0)] f := by
    rw [←hCover]
    apply (ae_restrict_iUnion_iff _ _).mpr
    intro n
    filter_upwards [hRep n,ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx hmem
    have he : F n x = f x := hx
    rw [hValue n x ⟨hmem.1.le,hmem.2⟩,hSameTrace n] at he
    exact he
  have hdg : deriv G =ᵐ[volume.restrict (Ioi 0)] d := by
    rw [←hCover]
    apply (ae_restrict_iUnion_iff _ _).mpr
    intro n
    filter_upwards [ae_restrict_of_ae (hInt (u n) (hu n)).ae_hasDerivAt_integral,
      ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hdiff hx
    have hmem : x ∈ uIcc 0 (u n) := by
      rw [uIcc_of_le (hu n)]
      exact ⟨hx.1.le,hx.2⟩
    exact ((hdiff hmem 0 (by simp [hu n])).const_add (F 0 0)).deriv
  have hdSq : IntegrableOn (fun x => (d x)^2) (Ioi 0) := by
    simp only [IntegrableOn]
    simpa only [Real.norm_eq_abs,sq_abs] using
      (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd
  have hgradSq : (fun x => (deriv G x)^2) =ᵐ[volume.restrict (Ioi 0)] (fun x => (d x)^2) :=
    hdg.mono fun _ hx => congrArg (fun t : ℝ => t^2) hx
  have hmass : massDensity b G =ᵐ[volume.restrict (Ioi 0)] massDensity b f :=
    hg.mono fun x hx => by simp only [massDensity,hx]
  obtain ⟨hGmass,hIneq⟩ := halfline_cusp_hardy_of_absolutelyContinuous b hb G hG
    (hdSq.congr hgradSq.symm)
  refine ⟨G,hG,hg,hdg,hGmass.congr hmass,?_⟩
  rw [integral_congr_ae hmass,integral_congr_ae hgradSq] at hIneq
  exact hIneq

end WP.V5.Spectral.CuspHardy
