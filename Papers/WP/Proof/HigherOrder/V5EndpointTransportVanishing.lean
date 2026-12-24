import Papers.WP.Proof.HigherOrder.TransportQuotientBounds
import Papers.WP.Proof.HigherOrder.TransportFromRemainders

set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter PowerSeries ComplexCanonical
open scoped Topology

lemma endpoint_transport_vanishing_proved (P : PsiTheory) :
    (∀ p j : ℕ, 1 ≤ p → 1 ≤ j → transportCoefficient P p j y₀ = 0) ∧
    (∃ (U V : Set ℂ) (γ q : ℕ → ℕ → ℂ → ℂ) (C : ℝ),
      IsOpen U ∧ IsOpen V ∧ V ⊆ U ∧ 0 < C ∧
      (∀ Y ∈ Icc (0:ℝ) y₀, (Y:ℂ) ∈ V) ∧
      ∀ p j : ℕ, 1 ≤ p → 1 ≤ j →
        AnalyticOnNhd ℂ (γ p j) U ∧ AnalyticOnNhd ℂ (q p j) V ∧
        (∀ Y ∈ Icc (0:ℝ) y₀, γ p j Y = (transportCoefficient P p j Y:ℂ)) ∧
        (∀ Y ∈ Ico (0:ℝ) y₀, q p j Y = (transportCoefficient P p j Y/(A Y*r Y):ℂ)) ∧
        BddAbove {‖γ p j z‖ | z ∈ U} ∧
        (∀ B : ℝ, 0 ≤ B → (∀ z ∈ U, ‖γ p j z‖ ≤ B) →
          ∀ z ∈ V, ‖q p j z‖ ≤ C*B)) := by
  refine ⟨fun p j hp hj => WP.HigherOrder.transportCoefficient_critical P p j hp hj, ?_⟩
  obtain ⟨Ω,R,C,B,M,hΩ,hΩv,hcover,hC,hB,hM,hR,hunit,hraw,hR0,hR',hA,hAne,hca,hInv⟩:=common_complex_inverse_cusp_bounds P
  have hc:(y₀:ℂ)∈Ω:=hcover y₀ ⟨y₀_pos.le,le_rfl⟩
  obtain ⟨ε,hε,hεsub⟩:=Metric.isOpen_iff.mp hΩ (y₀:ℂ) hc
  let R₀:=ε/2
  have hR₀:0<R₀:=by dsimp[R₀];positivity
  have hball:Metric.closedBall (y₀:ℂ) R₀⊆Ω:=by
    intro z hz
    apply hεsub
    rw[Metric.mem_ball]
    have hb:=Metric.mem_closedBall.mp hz
    dsimp[R₀] at hb
    linarith
  have hdR:=WP.Analysis.dslope_analyticOnNhd_complex Ω hΩ R hR y₀ hc
  let d:ℂ→ℂ:=fun z=>kernelA R z*dslope R (y₀:ℂ) z
  have hda:AnalyticOnNhd ℂ d Ω:=hA.mul hdR
  let S:Set ℂ:=Complex.ofReal '' Icc (0:ℝ) y₀
  have hSc:IsCompact S:=isCompact_Icc.image Complex.continuous_ofReal
  have hSΩ:S⊆Ω:=by rintro z ⟨Y,hY,rfl⟩;exact hcover Y hY
  have hdc:∀z∈Ω,∀w:ℂ,ContinuousAt (fun a : ℂ × ℂ => d a.1) (z,w):=by
    intro z hz w
    simpa only[Function.comp_def] using (hda z hz).continuousAt.comp
      (continuous_fst.continuousAt : ContinuousAt (Prod.fst : ℂ × ℂ → ℂ) (z,w))
  have hdzero:∀z∈S,∀w∈({0}:Set ℂ),d z≠0:=by
    rintro z ⟨Y,hY,rfl⟩ w hw
    dsimp[d]
    apply mul_ne_zero (hAne _ (hcover Y hY))
    by_cases he:Y=y₀
    · subst Y
      rw[dslope_same,hR']
      norm_num
    · have hYi:Y∈Ico (0:ℝ) y₀:=⟨hY.1,lt_of_le_of_ne hY.2 he⟩
      have hne:R (Y:ℂ)≠0:=by rw[hraw Y hYi];exact_mod_cast (r_pos Y hYi).ne'
      intro hz
      have hf:=sub_smul_dslope R (y₀:ℂ) (Y:ℂ)
      simp only[hz,smul_zero,hR0,sub_zero] at hf
      exact hne hf.symm
  obtain ⟨W,hW,hSW,hWC,hWΩ,Md,hMd,hdb⟩:=WP.Analysis.compact_nonzero_parameter_uniform_bound
    Ω S {0} hΩ hSc isCompact_singleton (singleton_nonempty 0) hSΩ (fun z _=>d z) (fun z _=>d z) hdc hdc hdzero
  have hcoverW:∀Y∈Icc (0:ℝ) y₀,(Y:ℂ)∈W:=fun Y hY=>hSW ⟨Y,hY,rfl⟩
  obtain ⟨V,hV,hVconv,hVcover,hVW⟩:=WP.Analysis.exists_convex_physical_neighborhood W hW hcoverW
  have hVΩ:V⊆Ω:=hVW.trans (subset_closure.trans hWΩ)
  let γ : ℕ → ℕ → ℂ → ℂ := fun p j => ComplexCanonical.transportCoefficient P R p j
  let q : ℕ → ℕ → ℂ → ℂ := fun p j z => dslope (γ p j) (y₀:ℂ) z/d z
  refine ⟨Ω,V,γ,q,2*Md/R₀,hΩ,hV,hVΩ,by positivity,hVcover,?_⟩
  intro p j hp hj
  let G : ℂ → ℂ := γ p j
  let Mj : ℝ := C*B^(j+1)*scalarOrderWeight (M:ℝ) (j+1) p^(2*(j+1))
  have hG : AnalyticOnNhd ℂ G Ω :=
    transportCoefficient_analyticOnNhd Ω P R p j (fun n => hca n p hp)
  have hGr (Y : ℝ) (hY : Y ∈ Icc (0:ℝ) y₀) : G Y = (WP.HigherOrder.transportCoefficient P p j Y:ℂ) :=
    transportCoefficient_restrict_closed Ω hΩ hcover P R hR hR0 hraw hunit p j Y hY
  have hG0 : G (y₀:ℂ) = 0 := by
    rw [hGr y₀ ⟨y₀_pos.le,le_rfl⟩,WP.HigherOrder.transportCoefficient_critical P p j hp hj]
    rfl
  have hGb : ∀ z ∈ Ω, ‖G z‖ ≤ Mj := fun z hz => hInv (j+1) p hp z hz
  have hdG := WP.Analysis.dslope_analyticOnNhd_complex Ω hΩ G hG y₀ hc
  have hq : AnalyticOnNhd ℂ (q p j) V := by
    intro z hz
    exact (hdG z (hVΩ hz)).div (hda z (hVΩ hz))
      (hdb z (subset_closure (hVW hz)) 0 (mem_singleton 0)).1
  refine ⟨hG,hq,hGr,?_,?_,?_⟩
  · intro Y hYi
    have hYc : Y ∈ Icc (0:ℝ) y₀ := ⟨hYi.1,hYi.2.le⟩
    have hδ : (Y:ℂ)-(y₀:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne_of_lt hYi.2)
    have hAa : kernelA R (Y:ℂ) ≠ 0 := hAne _ (hcover Y hYc)
    have hRa : R (Y:ℂ) ≠ 0 := by rw [hraw Y hYi]; exact_mod_cast (r_pos Y hYi).ne'
    have hval : q p j (Y:ℂ) = G (Y:ℂ)/(kernelA R (Y:ℂ)*R (Y:ℂ)) := by
      change dslope G (y₀:ℂ) (Y:ℂ)/(kernelA R (Y:ℂ)*dslope R (y₀:ℂ) (Y:ℂ)) = _
      rw [dslope_of_ne G (by exact_mod_cast ne_of_lt hYi.2),dslope_of_ne R (by exact_mod_cast ne_of_lt hYi.2)]
      simp only [slope,hG0,hR0,vsub_eq_sub,sub_zero,smul_eq_mul]
      field_simp [hδ,hAa,hRa]
    have hAr : kernelA R (Y:ℂ) = (A Y:ℂ) :=
      (actual_kernel_inputs_restrict_closed Ω hΩ hcover R hR hR0 hraw hunit Y hYc).1
    rw [hGr Y hYc,hAr,hraw Y hYi] at hval
    simpa only [Complex.ofReal_div,Complex.ofReal_mul] using hval
  · refine ⟨Mj,?_⟩
    rintro b ⟨z,hz,rfl⟩
    exact hGb z hz
  · intro N hN hGN z hz
    have hDb : ‖(d z)⁻¹‖ ≤ Md := (hdb z (subset_closure (hVW hz)) 0 (mem_singleton 0)).2.1
    have hDs := WP.Analysis.dslope_uniform_norm_bound Ω (y₀:ℂ) R₀ N hR₀ hN
      hball G hG hG0 hGN z (hVΩ hz)
    change ‖dslope G (y₀:ℂ) z/d z‖ ≤ _
    rw [div_eq_mul_inv,norm_mul]
    have hb := mul_le_mul hDs hDb (norm_nonneg _) (by positivity : 0 ≤ 2*N/R₀)
    apply hb.trans_eq
    ring

end WP.HigherOrder.V5
