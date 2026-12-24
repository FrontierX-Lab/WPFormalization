import Papers.WP.Proof.HigherOrder.V5EndpointTransportVanishing
import Papers.WP.Proof.Volumes.SecondTransportProof
import Papers.WP.Proof.HigherOrder.SecondCoefficientCoherence
import Papers.WP.Proof.HigherOrder.CriticalCuspExact

set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter Asymptotics
open scoped Topology

lemma second_transport_proved (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    (∀ Y ∈ Icc (0:ℝ) y₀,
      transportGamma p Y = transportBeta p Y^2-transportBeta p Y-
        (∑' d : ℕ, bCoeff Y (d+1)*secondProfile Y ((d+1)::List.replicate p 0))/A Y) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      ∀ Y ∈ Ico (0:ℝ) y₀,
        |A Y*r Y*deriv (fun v : ℝ => Real.log (markedF P g p (XR v))) Y-
          ((complexity g p:ℝ)+transportBeta p Y+transportGamma p Y/(complexity g p:ℝ))| ≤
            C/(complexity g p:ℝ)^2) ∧
    transportGamma p y₀ = 0 ∧
    (fun Y : ℝ => transportGamma p Y) =O[𝓝[<] y₀] (fun Y => y₀-Y) ∧
    (∃ (Ω : Set ℂ) (γ q : ℂ → ℂ) (C : ℝ), IsOpen Ω ∧ 0 < C ∧
      (∀ Y ∈ Icc (0:ℝ) y₀, (Y:ℂ) ∈ Ω) ∧
      AnalyticOnNhd ℂ γ Ω ∧ AnalyticOnNhd ℂ q Ω ∧
      (∀ Y ∈ Icc (0:ℝ) y₀, γ Y = (transportGamma p Y:ℂ)) ∧
      (∀ Y ∈ Ico (0:ℝ) y₀, q Y = (transportGamma p Y/(A Y*r Y):ℂ)) ∧
      (∀ z ∈ Ω, ‖q z‖ ≤ C)) ∧
    (∀ g : ℕ, 2 ≤ g →
      A y₀*W P g (p+1) y₀/((complexity g p:ℝ)*W P g p y₀) =
        1-(p:ℝ)/(5*(complexity g p:ℝ))) := by
  have hmom (Y : ℝ) (hY : Y ∈ Icc (0:ℝ) y₀) :
      secondDilatonMoment p Y = ∑' d : ℕ, bCoeff Y (d+1)*secondProfile Y ((d+1)::List.replicate p 0) := by
    have hs := secondDilatonMoment_summable p Y hY
    unfold secondDilatonMoment
    rw [←hs.sum_add_tsum_nat_add 1]
    simp only [Finset.sum_range_one]
    have hz : canonicalDilatonCoefficient Y 0 = 0 := by simp [canonicalDilatonCoefficient]
    rw [hz,zero_mul,zero_add]
    congr 1
  obtain ⟨_,U,V,γ,q,D,hU,hV,hVU,hD,hcover,hfamily⟩ := endpoint_transport_vanishing_proved P
  obtain ⟨hγ,hq,hγr,hqr,hbound,hdiv⟩ := hfamily p 1 hp (by norm_num)
  have hgr (Y : ℝ) (hY : Y ∈ Icc (0:ℝ) y₀) : γ p 1 Y = (transportGamma p Y:ℂ) := by
    rw [hγr Y hY,transportCoefficient_one P p Y hY]
  have hqtrace (Y : ℝ) (hY : Y ∈ Ico (0:ℝ) y₀) :
      q p 1 Y = (transportGamma p Y/(A Y*r Y):ℂ) := by
    rw [hqr Y hY,transportCoefficient_one P p Y ⟨hY.1,hY.2.le⟩]
  obtain ⟨B,hB⟩ := hbound
  have hγbound : ∀ z ∈ U, ‖γ p 1 z‖ ≤ max B 1 := by
    intro z hz
    exact (hB ⟨z,hz,rfl⟩).trans (le_max_left _ _)
  have hqbound := hdiv (max B 1) (le_trans zero_le_one (le_max_right _ _)) hγbound
  have hgammaO : (fun Y : ℝ => transportGamma p Y) =O[𝓝[<] y₀] (fun Y => y₀-Y) := by
    let f : ℝ → ℝ := fun Y => (γ p 1 (Y:ℂ)).re
    have hf : AnalyticAt ℝ f y₀ := (Complex.reCLM.analyticAt _).comp
      ((hγ _ (hVU (hcover y₀ ⟨y₀_pos.le,le_rfl⟩))).restrictScalars.comp (Complex.ofRealCLM.analyticAt y₀))
    have hf0 : f y₀ = 0 := by
      dsimp only [f]
      rw [hgr y₀ ⟨y₀_pos.le,le_rfl⟩,transportGamma_critical]
      rfl
    have ho := hf.differentiableAt.isBigO_sub.mono (nhdsWithin_le_nhds : 𝓝[<] y₀ ≤ 𝓝 y₀)
    simp only [hf0,sub_zero] at ho
    have ho' : f =O[𝓝[<] y₀] (fun Y => y₀-Y) := by simpa only [neg_sub] using ho.neg_right
    apply ho'.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsLT y₀_pos] with Y hY
    dsimp only [f]
    rw [hgr Y ⟨hY.1.le,hY.2.le⟩,Complex.ofReal_re]
  refine ⟨fun Y hY => ?_,?_,transportGamma_critical p,hgammaO,?_,?_⟩
  · rw [transportGamma_eq_secondDilatonMoment p Y hY,hmom Y hY]
  · obtain ⟨C,hC,G,he⟩ := WP.transport_equation_second_order_proof P p
    exact ⟨C,hC,max G 2,by omega,fun g hg => he g ((le_max_left _ _).trans hg)⟩
  · exact ⟨V,γ p 1,q p 1,D*max B 1,hV,mul_pos hD (lt_of_lt_of_le zero_lt_one (le_max_right _ _)),
      hcover,hγ.mono hVU,hq,hgr,hqtrace,hqbound⟩
  · intro g hg
    have he := critical_cusp_inverse_exact P g p hg hp
    calc
      _ = (cuspCorrection P g p y₀)⁻¹ := by
        simp only [cuspCorrection,div_eq_mul_inv,mul_inv_rev,inv_inv]
        ring
      _ = _ := he

end WP.HigherOrder.V5
