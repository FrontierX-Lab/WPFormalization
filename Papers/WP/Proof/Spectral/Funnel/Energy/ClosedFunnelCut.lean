import Papers.WP.Proof.Spectral.Funnel.Energy.CompactBandResidualBound
import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelCutoffLoss
import Papers.WP.Proof.Spectral.Funnel.Energy.RadialCutoffProfile
import Papers.WP.Proof.Spectral.CriticalMatching.MovingArea.FiniteActualIntegrals
import Papers.WP.Proof.Spectral.V5LaplacianClassicalBridges

/-! Formula (K.15) on the original complete quotient, including its operator
domain. Differences of nested physical cuts are genuine compact graph pairs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set Filter MeasureTheory Function WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open WP.V5.Stage1.MovingArea WP.V5.Task2.CriticalMoving.PartialSpectral
open scoped UpperHalfPlane MatrixGroups _root_.Topology InnerProductSpace

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem exponential_cutoff_tail_tendsto_zero (k : ℝ) (hk : 0 < k) (a : ℝ) :
    Tendsto (fun n : ℕ => Real.exp (-2*k*(a+n))) atTop (𝓝 0) := by
  have htop : Tendsto (fun n : ℕ => a + n) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    obtain ⟨N,hN⟩ := exists_nat_ge (b-a)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hbot := htop.atTop_mul_const_of_neg (show -2*k < 0 by linarith)
  have he : (Real.exp ∘ fun n : ℕ => (a+n)*(-2*k)) = fun n : ℕ => Real.exp (-2*k*(a+n)) := by
    funext n
    rw [Function.comp_apply, mul_comm]
  rw [← he]
  exact Real.tendsto_exp_atBot.comp hbot

/-- One fixed constant for the smooth physical cutoff profile on every model. -/
def uniformFunnelCutoffConstant : ℝ :=
  Classical.choose exists_uniform_funnel_radial_cutoff

theorem uniformFunnelCutoffConstant_pos : 0 < uniformFunnelCutoffConstant :=
  (Classical.choose_spec exists_uniform_funnel_radial_cutoff).1

/-- There is a uniform original radial cutoff with the true closed operator
residual bound (K.15) on the original model surface. -/
theorem actual_closed_funnel_cut_residual_supported_of_eigenGraph
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (u : ActualPDE.Surface Γ → ℂ) (k : ℝ) (hk : 0 < k)
    (hu : ActualPDE.IsEigenSection Γ (1/4-k^2) u)
    (hU : let U := hu.1.2.toLp u
      (U, (1/4-k^2 : ℝ) • U) ∈ ActualOperator.closedDifferentialGraph Γ)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1))) :
    let C := uniformFunnelCutoffConstant
    ∀ R l : ℝ, 0 < l → l ≤ R →
      ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
        (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧ (∀ r ≤ R, χ r = 1) ∧ (∀ r ≥ R+l, χ r = 0) ∧
        (∀ r, |deriv χ r| ≤ C / l) ∧ (∀ r, |deriv (deriv χ) r| ≤ C / l ^ 2) ∧
        deriv χ R = 0 ∧ deriv χ (R+l) = 0 ∧
        let w (x : ActualPDE.Surface Γ) := actualFunnelRadialCutoff Γ γ hγ χ x • u x
        ∃ hw : MemLp w 2 (OrbitSurface.area Γ), ∃ d : ActualOperator.H Γ,
          (hw.toLp w, d) ∈ ActualOperator.closedDifferentialGraph Γ ∧
          ‖d - (1/4-k^2 : ℝ) • hw.toLp w‖ ^ 2 ≤
            40 * C ^ 2 * l⁻¹ ^ 4 * Real.exp (-2*k*(R-l)) * ‖hu.1.2.toLp u‖ ^ 2 ∧
          ∀ g : ActualOperator.H Γ,
            (∀ᵐ x ∂OrbitSurface.area Γ, x ∈ (OrbitSurface.projection Γ ''
              ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ici R ×ˢ Ico (0 : ℝ) 1))) →
                g x = 0) →
            inner ℂ g (d - (1/4-k^2 : ℝ) • hw.toLp w) = 0 := by
  let C := uniformFunnelCutoffConstant
  have hProfiles := (Classical.choose_spec exists_uniform_funnel_radial_cutoff).2
  dsimp only
  intro R l hl hR
  have hR0 : 0 < R := hl.trans_le hR
  let β : ℝ := 1/4-k^2
  let U := hu.1.2.toLp u
  let μ := OrbitSurface.area Γ
  let L := ActualOperator.closedDifferentialGraph Γ
  let Tail (r : ℝ) := OrbitSurface.projection Γ ''
    ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ici r ×ˢ Ico (0 : ℝ) 1))
  choose χ hsmooth hbound hnear hfar hDer hDer₂ hEdge₁ hEdge₂ using
    fun n : ℕ => hProfiles (R+n) l hl
  change ∀ (n : ℕ) (r : ℝ), |deriv (χ n) r| ≤ C / l at hDer
  change ∀ (n : ℕ) (r : ℝ), |deriv (deriv (χ n)) r| ≤ C / l^2 at hDer₂
  let w (n : ℕ) (x : ActualPDE.Surface Γ) := actualFunnelRadialCutoff Γ γ hγ (χ n) x • u x
  have hLoss (n : ℕ) := actual_funnel_cutoff_loss Γ u k hk hu γ hγ (R+n)
    (by positivity) (χ n) (hsmooth n).continuous (hbound n) (hnear n) hinj
  let hw (n : ℕ) : MemLp (w n) 2 μ := (hLoss n).1
  let W (n : ℕ) := (hw n).toLp (w n)
  have hW (n : ℕ) : ‖W n - U‖ ^ 2 ≤ Real.exp (-2*k*(R+n)) * ‖U‖ ^ 2 := by
    rw [norm_sub_rev, ← MemLp.toLp_sub hu.1.2 (hw n), norm_toLp_sq_eq_integral,
      show ‖U‖ ^ 2 = (∫ x, ‖u x‖ ^ 2 ∂μ) from norm_toLp_sq_eq_integral μ u hu.1.2]
    exact (hLoss n).2
  have hWlim : Tendsto W atTop (𝓝 U) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    have hM := (exponential_cutoff_tail_tendsto_zero k hk R).mul_const (‖U‖ ^ 2)
    rw [zero_mul] at hM
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hM (Iio_mem_nhds (sq_pos_of_pos hε)))
    refine ⟨N,fun n hn => ?_⟩
    rw [dist_eq_norm]
    by_contra! h
    exact (not_lt_of_ge (pow_le_pow_left₀ hε.le h 2)) ((hW n).trans_lt (hN n hn))
  have hDA (n : ℕ) : Differentiable ℝ (χ n) := (hsmooth n).differentiable (by simp)
  have hDDA (n : ℕ) : Differentiable ℝ (deriv (χ n)) := by
    have h : ContDiff ℝ 2 (χ n) := (hsmooth n).of_le (by simp)
    rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num, contDiff_succ_iff_deriv] at h
    exact h.2.2.differentiable (by simp)
  let B (n : ℕ) := 40*C^2*l⁻¹^4 * Real.exp (-2*k*(R+n-l)) * ‖U‖^2
  have hBlim : Tendsto B atTop (𝓝 0) := by
    have h := ((exponential_cutoff_tail_tendsto_zero k hk (R-l)).const_mul
      (40*C^2*l⁻¹^4)).mul_const (‖U‖ ^ 2)
    simp only [mul_zero, zero_mul] at h
    apply h.congr'
    exact Eventually.of_forall fun n => by dsimp only [B]; rw [sub_add_eq_add_sub]
  have hPair (m n : ℕ) : ∃ d : ActualOperator.H Γ,
      (W m - W n,d) ∈ L ∧ ‖d - β • (W m - W n)‖ ^ 2 ≤ B (min m n) ∧
      ∀ᵐ x ∂μ, x ∉ Tail (R + (min m n : ℕ)) → (d - β • (W m - W n)) x = 0 := by
    let a := R + (min m n : ℕ)
    let b := R + (max m n : ℕ) + l
    let ψ := χ m - χ n
    have hminm : (min m n : ℕ) ≤ m := min_le_left _ _
    have hminn : (min m n : ℕ) ≤ n := min_le_right _ _
    have hmmax : (m : ℝ) ≤ (max m n : ℕ) := by exact_mod_cast le_max_left m n
    have hnmax : (n : ℝ) ≤ (max m n : ℕ) := by exact_mod_cast le_max_right m n
    have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := (hsmooth m).sub (hsmooth n)
    have hZero (r : ℝ) (hr : r ∉ Icc a b) : ψ r = 0 := by
      have hol : r < a ∨ b < r := by
        contrapose! hr
        exact ⟨hr.1,hr.2⟩
      have hMinM : ((min m n : ℕ) : ℝ) ≤ m := by exact_mod_cast hminm
      have hMinN : ((min m n : ℕ) : ℝ) ≤ n := by exact_mod_cast hminn
      rcases hol with h | h
      · change χ m r - χ n r = 0
        rw [hnear m r (by dsimp only [a] at h; linarith),
          hnear n r (by dsimp only [a] at h; linarith), sub_self]
      · change χ m r - χ n r = 0
        rw [hfar m r (by dsimp only [b] at h; linarith),
          hfar n r (by dsimp only [b] at h; linarith), sub_self]
    have h1 (r : ℝ) (_ : a ≤ r) : |deriv ψ r| ≤ (2*C)*l⁻¹ := by
      rw [show deriv ψ r = deriv (χ m) r - deriv (χ n) r from
        deriv_sub (hDA m r) (hDA n r)]
      exact (abs_sub _ _).trans (by nlinarith [hDer m r, hDer n r, div_eq_mul_inv C l])
    have h2 (r : ℝ) (_ : a ≤ r) : |deriv (deriv ψ) r| ≤ (2*C)*l⁻¹^2 := by
      have h := funext fun z => deriv_sub (hDA m z) (hDA n z)
      rw [show deriv ψ = deriv (χ m) - deriv (χ n) from h,
        deriv_sub (hDDA m r) (hDDA n r)]
      exact (abs_sub _ _).trans (by
        have hm := hDer₂ m r
        have hn := hDer₂ n r
        rw [div_eq_mul_inv, ← inv_pow] at hm hn
        nlinarith)
    obtain ⟨hV,d,hd,_,hVd,hVzero,hBnd⟩ := actual_compact_funnel_band_residual_bound_supported
      Γ u k hk hu γ hγ a l b (2*C) hl (hR.trans (le_add_of_nonneg_right (by positivity)))
      ψ hψ hZero h1 h2 hinj
    let V (x : ActualPDE.Surface Γ) := (1 -
      actualFunnelRadialCutoff Γ γ hγ (fun r => 1 - ψ r) x) • u x
    have hVeq : V = w m - w n := by
      funext x
      change (1 - actualFunnelRadialCutoff Γ γ hγ (fun r => 1 - (χ m r-χ n r)) x) • u x =
        (actualFunnelRadialCutoff Γ γ hγ (χ m) x • u x) -
          (actualFunnelRadialCutoff Γ γ hγ (χ n) x • u x)
      rw [← actual_funnel_cutoff_sub Γ γ hγ (χ m) (χ n) hinj x, sub_smul]
    have hVLp : hV.2.toLp V = W m - W n := by
      rw [← MemLp.toLp_sub (hw m) (hw n)]
      exact MemLp.toLp_congr hV.2 ((hw m).sub (hw n)) (Eventually.of_forall (congrFun hVeq))
    refine ⟨hd.toLp d, ?_, ?_, ?_⟩
    · rw [← hVLp]
      exact subset_closure (Submodule.subset_span hVd)
    · rw [← hVLp, ← MemLp.toLp_const_smul β hV.2, ← MemLp.toLp_sub hd (hV.2.const_smul β),
        norm_toLp_sq_eq_integral]
      have h := hBnd.trans_eq (show _ = B (min m n) by
        dsimp only [B, a]
        rw [norm_toLp_sq_eq_integral μ u hu.1.2]
        ring)
      exact h
    · rw [← hVLp, ← MemLp.toLp_const_smul β hV.2, ← MemLp.toLp_sub hd (hV.2.const_smul β)]
      filter_upwards [(hd.sub (hV.2.const_smul β)).coeFn_toLp] with x hx hOut
      exact hx.trans (hVzero x hOut)
  choose D hD hN hNZ using hPair
  let F (n : ℕ) := D n 0 - β • (W n - W 0)
  have hLinear (m n : ℕ) : D m 0 - D n 0 = D m n := by
    have hh := L.sub_mem (L.sub_mem (hD m 0) (hD n 0)) (hD m n)
    have hz := hG _ hh (by change W m-W 0-(W n-W 0)-(W m-W n) = 0; abel)
    exact sub_eq_zero.mp hz
  have hFn (m n : ℕ) : ‖F m - F n‖ ^ 2 ≤ B (min m n) := by
    have hEq : F m - F n = D m n - β • (W m - W n) := by
      dsimp only [F]
      rw [← hLinear m n]
      module
    rw [hEq]
    exact hN m n
  have hF : CauchySeq F := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN'⟩ := eventually_atTop.1 (hBlim (Iio_mem_nhds (sq_pos_of_pos hε)))
    refine ⟨N,fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    by_contra! h
    exact (not_lt_of_ge (pow_le_pow_left₀ hε.le h 2))
      ((hFn m n).trans_lt (hN' _ (le_min hm hn)))
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete hF
  have hFbd : ‖f‖ ^ 2 ≤ B 0 :=
    le_of_tendsto (hf.norm.pow 2) (Eventually.of_forall fun n => by
      simpa only [Nat.min_zero] using hN n 0)
  have hFSupp (n : ℕ) : ∀ᵐ x ∂μ, x ∉ Tail R → F n x = 0 := by
    simpa only [Nat.min_zero, Nat.cast_zero, add_zero, F] using hNZ n 0
  have hOrth (g : ActualOperator.H Γ) (hg : ∀ᵐ x ∂μ, x ∈ Tail R → g x = 0) :
      inner ℂ g f = 0 := by
    have hEq (n : ℕ) : inner ℂ g (F n) = 0 := by
      rw [L2.inner_def]
      apply integral_eq_zero_of_ae
      filter_upwards [hg, hFSupp n] with x hx hy
      by_cases h : x ∈ Tail R
      · rw [hx h, inner_zero_left]; rfl
      · rw [hy h, inner_zero_right]; rfl
    have h₁ : Tendsto (fun n => inner ℂ g (F n)) atTop (𝓝 (inner ℂ g f)) :=
      ((continuous_const.inner continuous_id).tendsto f).comp hf
    have h₂ : Tendsto (fun n => inner ℂ g (F n)) atTop (𝓝 0) := by
      simp only [hEq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique h₁ h₂
  have hConvD : Tendsto (fun n => D n 0) atTop (𝓝 (f + β • (U-W 0))) := by
    have h := hf.add ((hWlim.sub_const (W 0)).const_smul β)
    exact h.congr' (Eventually.of_forall fun n => sub_add_cancel _ _)
  have hTail : (U-W 0, f + β • (U-W 0)) ∈ L :=
    (ActualOperator.compactCoreGraph Γ).isClosed_topologicalClosure.mem_of_tendsto
      ((hWlim.sub_const (W 0)).prodMk_nhds hConvD)
      (Eventually.of_forall fun n => hD n 0)
  let d := β • W 0 - f
  have hd : (W 0, d) ∈ L := by
    have he : (U, β • U) - (U-W 0, f + β • (U-W 0)) = (W 0, d) := by
      apply Prod.ext
      · change U-(U-W 0) = W 0
        abel
      · change β • U - (f + β • (U-W 0)) = β • W 0 - f
        module
    rw [← he]
    exact L.sub_mem hU hTail
  refine ⟨χ 0, hsmooth 0, hbound 0, ?_, ?_, hDer 0, hDer₂ 0, ?_, ?_, hw 0, d, hd, ?_, ?_⟩
  · simpa only [Nat.cast_zero, add_zero] using hnear 0
  · simpa only [Nat.cast_zero, add_zero] using hfar 0
  · simpa only [Nat.cast_zero, add_zero] using hEdge₁ 0
  · simpa only [Nat.cast_zero, add_zero] using hEdge₂ 0
  · have he : d - β • W 0 = -f := by dsimp only [d]; abel
    change ‖d - β • W 0‖ ^ 2 ≤ _
    rw [he, norm_neg]
    simpa only [B, Nat.cast_zero, add_zero] using hFbd
  · intro g hg
    have he : d - β • W 0 = -f := by dsimp only [d]; abel
    change inner ℂ g (d - β • W 0) = 0
    rw [he, inner_neg_right, hOrth g hg, neg_zero]

/-- The actual closed graph contains every pair given by an actual operator
eigenvector and its eigenvalue. -/
theorem actual_laplacian_graph_of_eigenvector
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (β : ℝ) (U : ActualOperator.H Γ)
    (hEig : U ∈ eigenspace (ActualOperator.laplacian Γ hG) β) :
    (U, β • U) ∈ ActualOperator.closedDifferentialGraph Γ := by
  let A := ActualOperator.laplacian Γ hG
  obtain ⟨x,hx,hxEq⟩ := Submodule.mem_map.mp hEig
  change (x : ActualOperator.H Γ) = U at hxEq
  have hxA : A x = β • U := by
    apply sub_eq_zero.mp
    have ht := LinearMap.mem_ker.mp hx
    change A x - (β : ℂ) • (x : ActualOperator.H Γ) = 0 at ht
    rw [hxEq] at ht
    rw [← IsScalarTower.algebraMap_smul ℂ β U]
    exact ht
  rw [← ActualOperator.laplacian_graph Γ hG]
  exact (LinearPMap.mem_graph_iff A).mpr ⟨x, hxEq, hxA⟩

/-- Existing classical PDE identification supplies the uncut eigenpair;
the cutoff graph and estimates are proved separately. -/
theorem actual_eigenSection_graph
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (u : ActualPDE.Surface Γ → ℂ) (β : ℝ) (hu : ActualPDE.IsEigenSection Γ β u) :
    let U := hu.1.2.toLp u
    (U, β • U) ∈ ActualOperator.closedDifferentialGraph Γ := by
  dsimp only
  apply actual_laplacian_graph_of_eigenvector Γ hG β
  change _ ∈ (eigenspace (ActualOperator.laplacian Γ hG) β : Set (ActualOperator.H Γ))
  rw [ActualOperator.eigenspace_carrier_eq_pde Γ hG β]
  exact ⟨u, hu, rfl⟩

/-- There is a uniform original radial cutoff with the true closed operator
residual bound (K.15) on the original model surface. -/
theorem actual_closed_funnel_cut_residual_supported
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (u : ActualPDE.Surface Γ → ℂ) (k : ℝ) (hk : 0 < k)
    (hu : ActualPDE.IsEigenSection Γ (1/4-k^2) u)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1))) :
    let C := uniformFunnelCutoffConstant
    ∀ R l : ℝ, 0 < l → l ≤ R →
      ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
        (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧ (∀ r ≤ R, χ r = 1) ∧ (∀ r ≥ R+l, χ r = 0) ∧
        (∀ r, |deriv χ r| ≤ C / l) ∧ (∀ r, |deriv (deriv χ) r| ≤ C / l ^ 2) ∧
        deriv χ R = 0 ∧ deriv χ (R+l) = 0 ∧
        let w (x : ActualPDE.Surface Γ) := actualFunnelRadialCutoff Γ γ hγ χ x • u x
        ∃ hw : MemLp w 2 (OrbitSurface.area Γ), ∃ d : ActualOperator.H Γ,
          (hw.toLp w, d) ∈ ActualOperator.closedDifferentialGraph Γ ∧
          ‖d - (1/4-k^2 : ℝ) • hw.toLp w‖ ^ 2 ≤
            40 * C ^ 2 * l⁻¹ ^ 4 * Real.exp (-2*k*(R-l)) * ‖hu.1.2.toLp u‖ ^ 2 ∧
          ∀ g : ActualOperator.H Γ,
            (∀ᵐ x ∂OrbitSurface.area Γ, x ∈ (OrbitSurface.projection Γ ''
              ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ici R ×ˢ Ico (0 : ℝ) 1))) →
                g x = 0) →
            inner ℂ g (d - (1/4-k^2 : ℝ) • hw.toLp w) = 0 := by
  exact actual_closed_funnel_cut_residual_supported_of_eigenGraph Γ hG u k hk hu
    (actual_eigenSection_graph Γ hG u _ hu) γ hγ hinj

theorem actual_closed_funnel_cut_residual_uniform_of_eigenGraph
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (u : ActualPDE.Surface Γ → ℂ) (k : ℝ) (hk : 0 < k)
    (hu : ActualPDE.IsEigenSection Γ (1/4-k^2) u)
    (hU : let U := hu.1.2.toLp u
      (U, (1/4-k^2 : ℝ) • U) ∈ ActualOperator.closedDifferentialGraph Γ)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1))) :
    let C := uniformFunnelCutoffConstant
    ∀ R l : ℝ, 0 < l → l ≤ R →
      ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
        (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧ (∀ r ≤ R, χ r = 1) ∧ (∀ r ≥ R+l, χ r = 0) ∧
        (∀ r, |deriv χ r| ≤ C / l) ∧ (∀ r, |deriv (deriv χ) r| ≤ C / l ^ 2) ∧
        deriv χ R = 0 ∧ deriv χ (R+l) = 0 ∧
        let w (x : ActualPDE.Surface Γ) := actualFunnelRadialCutoff Γ γ hγ χ x • u x
        ∃ hw : MemLp w 2 (OrbitSurface.area Γ), ∃ d : ActualOperator.H Γ,
          (hw.toLp w, d) ∈ ActualOperator.closedDifferentialGraph Γ ∧
          ‖d - (1/4-k^2 : ℝ) • hw.toLp w‖ ^ 2 ≤
            40 * C ^ 2 * l⁻¹ ^ 4 * Real.exp (-2*k*(R-l)) * ‖hu.1.2.toLp u‖ ^ 2 := by
  dsimp only
  intro R l hl hR
  obtain ⟨χ,hsm,hb,hn,hf,h₁,h₂,hr,he,hw,d,hd,hBound,_⟩ :=
    actual_closed_funnel_cut_residual_supported_of_eigenGraph Γ hG u k hk hu hU γ hγ hinj R l hl hR
  exact ⟨χ,hsm,hb,hn,hf,h₁,h₂,hr,he,hw,d,hd,hBound⟩

theorem actual_closed_funnel_cut_residual_uniform
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (u : ActualPDE.Surface Γ → ℂ) (k : ℝ) (hk : 0 < k)
    (hu : ActualPDE.IsEigenSection Γ (1/4-k^2) u)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1))) :
    let C := uniformFunnelCutoffConstant
    ∀ R l : ℝ, 0 < l → l ≤ R →
      ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
        (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧ (∀ r ≤ R, χ r = 1) ∧ (∀ r ≥ R+l, χ r = 0) ∧
        (∀ r, |deriv χ r| ≤ C / l) ∧ (∀ r, |deriv (deriv χ) r| ≤ C / l ^ 2) ∧
        deriv χ R = 0 ∧ deriv χ (R+l) = 0 ∧
        let w (x : ActualPDE.Surface Γ) := actualFunnelRadialCutoff Γ γ hγ χ x • u x
        ∃ hw : MemLp w 2 (OrbitSurface.area Γ), ∃ d : ActualOperator.H Γ,
          (hw.toLp w, d) ∈ ActualOperator.closedDifferentialGraph Γ ∧
          ‖d - (1/4-k^2 : ℝ) • hw.toLp w‖ ^ 2 ≤
            40 * C ^ 2 * l⁻¹ ^ 4 * Real.exp (-2*k*(R-l)) * ‖hu.1.2.toLp u‖ ^ 2 := by
  dsimp only
  intro R l hl hR
  obtain ⟨χ,hsm,hb,hn,hf,h₁,h₂,hr,he,hw,d,hd,hBound,_⟩ :=
    actual_closed_funnel_cut_residual_supported Γ hG u k hk hu γ hγ hinj R l hl hR
  exact ⟨χ,hsm,hb,hn,hf,h₁,h₂,hr,he,hw,d,hd,hBound⟩

theorem actual_closed_funnel_cut_residual_of_eigenGraph
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (u : ActualPDE.Surface Γ → ℂ) (k : ℝ) (hk : 0 < k)
    (hu : ActualPDE.IsEigenSection Γ (1/4-k^2) u)
    (hU : let U := hu.1.2.toLp u
      (U, (1/4-k^2 : ℝ) • U) ∈ ActualOperator.closedDifferentialGraph Γ)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1))) :
    ∃ C : ℝ, 0 < C ∧ ∀ R l : ℝ, 0 < l → l ≤ R →
      ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
        (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧ (∀ r ≤ R, χ r = 1) ∧ (∀ r ≥ R+l, χ r = 0) ∧
        (∀ r, |deriv χ r| ≤ C / l) ∧ (∀ r, |deriv (deriv χ) r| ≤ C / l ^ 2) ∧
        deriv χ R = 0 ∧ deriv χ (R+l) = 0 ∧
        let w (x : ActualPDE.Surface Γ) := actualFunnelRadialCutoff Γ γ hγ χ x • u x
        ∃ hw : MemLp w 2 (OrbitSurface.area Γ), ∃ d : ActualOperator.H Γ,
          (hw.toLp w, d) ∈ ActualOperator.closedDifferentialGraph Γ ∧
          ‖d - (1/4-k^2 : ℝ) • hw.toLp w‖ ^ 2 ≤
            40 * C ^ 2 * l⁻¹ ^ 4 * Real.exp (-2*k*(R-l)) * ‖hu.1.2.toLp u‖ ^ 2 := by
  exact ⟨uniformFunnelCutoffConstant, uniformFunnelCutoffConstant_pos,
    actual_closed_funnel_cut_residual_uniform_of_eigenGraph Γ hG u k hk hu hU γ hγ hinj⟩

theorem actual_closed_funnel_cut_residual
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (u : ActualPDE.Surface Γ → ℂ) (k : ℝ) (hk : 0 < k)
    (hu : ActualPDE.IsEigenSection Γ (1/4-k^2) u)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1))) :
    ∃ C : ℝ, 0 < C ∧ ∀ R l : ℝ, 0 < l → l ≤ R →
      ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
        (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧ (∀ r ≤ R, χ r = 1) ∧ (∀ r ≥ R+l, χ r = 0) ∧
        (∀ r, |deriv χ r| ≤ C / l) ∧ (∀ r, |deriv (deriv χ) r| ≤ C / l ^ 2) ∧
        deriv χ R = 0 ∧ deriv χ (R+l) = 0 ∧
        let w (x : ActualPDE.Surface Γ) := actualFunnelRadialCutoff Γ γ hγ χ x • u x
        ∃ hw : MemLp w 2 (OrbitSurface.area Γ), ∃ d : ActualOperator.H Γ,
          (hw.toLp w, d) ∈ ActualOperator.closedDifferentialGraph Γ ∧
          ‖d - (1/4-k^2 : ℝ) • hw.toLp w‖ ^ 2 ≤
            40 * C ^ 2 * l⁻¹ ^ 4 * Real.exp (-2*k*(R-l)) * ‖hu.1.2.toLp u‖ ^ 2 := by
  exact ⟨uniformFunnelCutoffConstant, uniformFunnelCutoffConstant_pos,
    actual_closed_funnel_cut_residual_uniform Γ hG u k hk hu γ hγ hinj⟩

end WP.V5.Spectral.FunnelModes
