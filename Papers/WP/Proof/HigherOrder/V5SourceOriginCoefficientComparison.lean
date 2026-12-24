import Papers.WP.Proof.HigherOrder.V5SourceOriginGermCompatibility
import Papers.WP.Proof.HigherOrder.V5OriginActualModelComparison
import Papers.WP.Proof.Analysis.V5SmallIndexActualQPositive

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
open scoped Topology

/-- Transfer the already proved origin comparison to the prescribed global
source by analytic identity. The finite cutoff is exactly the input kappa. -/
lemma source_origin_coefficient_comparison (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p)
    (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc Yc : ℂ → ℂ) (C B κ a H0 : ℝ)
    (hfamily : MarkedGevreyOneFamily P p Ω L C B)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc)
    (hκ : 0 < κ) (ha : 0 < a) (hH0 : 0 < H0)
    (hmodels : ∀ g : ℕ, H0 ≤ (complexity g p:ℝ) →
      let h : ℝ := complexity g p
      let J := ⌊κ*h⌋₊
      B*((J:ℝ)+1)/h ≤ 1/2 ∧
      (∀ z ∈ Ω, ‖finiteMarkedFactor L h J z-1‖ ≤ 2*C*B/h ∧
        1/2 ≤ ‖finiteMarkedFactor L h J z‖ ∧ ‖finiteMarkedFactor L h J z‖ ≤ 2 ∧
        finiteMarkedFactor L h J z ≠ 0) ∧
      (∀ Y ∈ Icc (0:ℝ) y₀, finiteMarkedFactor L h J Y = (realFiniteMarkedFactor P p h J Y:ℂ)) ∧
      (∀ Y ∈ Ico (0:ℝ) y₀, |(Real.pi*markedF P g p (XR Y)/markedModel g p Y)/
        realFiniteMarkedFactor P p h J Y-1| ≤ 2*C*Real.exp (-a*h))) :
    ∃ ν0 Ce be H : ℝ, 0 < ν0 ∧ 0 < Ce ∧ 0 < be ∧ 0 < H ∧
      ∀ g k : ℕ, H ≤ (complexity g p:ℝ) → (k:ℝ)/(complexity g p:ℝ) ≤ ν0 →
        ‖WP.coeff (sourceMarkedFunction P g p) k-WP.coeff (sourceFiniteModel g p L S Bc Yc κ) k‖ ≤
          Ce*extractionQ g p k*Real.exp (-be*(complexity g p:ℝ)) := by
  obtain ⟨hΩ,hcover,hC,hB,hLa,_hL0,hLr,hLb⟩ := hfamily
  obtain ⟨S0,B0,ν0,Ce,be,H,hν0,hCe,hbe,hH,hS0,hB0,hSr,hBr,hcomp⟩ :=
    WP.Analysis.V5.origin_actual_coefficient_model_comparison_gevrey_one P p hp Ω L C B κ a H0
      hΩ hcover hC hB hκ ha hH0 hLa hLr hLb hmodels
  refine ⟨ν0,Ce,be,H,hν0,hCe,hbe,hH,?_⟩
  intro g k hg hk
  have hh : 0 < (complexity g p:ℝ) := hH.trans_le hg
  have hQ := WP.Analysis.V5.actual_extractionQ_positive g p k hh
  have hs : Stable g p := by
    have hn : 0 < complexity g p := by exact_mod_cast hh
    unfold Stable complexity at *
    omega
  have hM0 : (markedModel g p 0:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (markedModel_pos_parameter g p hs 0 ⟨le_rfl,y₀_pos⟩).ne'
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcoef := ordinary_source_normalized_origin_coefficient P g p k Ω U L S Bc Yc S0 B0 κ
    hsource hS0 hB0 hSr hBr
  have hratio : WP.coeff (normalizedFiniteMarkedModel P g p S0 B0 L ⌊κ*(complexity g p:ℝ)⌋₊) k /
      ((Real.pi*extractionQ g p k/markedModel g p 0:ℝ):ℂ) =
      WP.coeff (sourceFiniteModel g p L S Bc Yc κ) k/(extractionQ g p k:ℂ) := by
    rw [hcoef]
    simp only [Complex.ofReal_div,Complex.ofReal_mul]
    field_simp
  have he := hcomp g k hg hk
  dsimp only at he
  rw [hratio,←sub_div,norm_div,Complex.norm_of_nonneg hQ.le] at he
  have hb := (div_le_iff₀ hQ).mp he
  change ‖WP.coeff (sourceMarkedFunction P g p) k-WP.coeff (sourceFiniteModel g p L S Bc Yc κ) k‖ ≤ _ at hb
  exact hb.trans_eq (by ring)

end WP.HigherOrder.V5
