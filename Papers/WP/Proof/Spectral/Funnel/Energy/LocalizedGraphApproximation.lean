import Papers.WP.Proof.Spectral.Funnel.Energy.GraphRadialMultiplierBound
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.CompactCoreRepresentatives

/-! A graph-limit state supported before the cutoff is approximated in its
own physical region. The approximation can exhaust both complete cusps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set Filter MeasureTheory Function WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel ConvexDomain Axial Axial.Classification Axial.CyclicCoordinates
open WP.V5.Stage1.CriticalTrials WP.V5.Task2.CriticalMoving.PartialSpectral
open scoped UpperHalfPlane MatrixGroups _root_.Topology

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A genuine source graph pair fixed by the radial cutoff is a graph-norm
limit of genuine compact tests entirely in the prescribed physical region.
The complete cusp part belongs to that region and needs no truncation in
the limiting vector. -/
theorem actual_radial_supported_graph_approximation
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (C : Set ℍ) (hc : IsClosed C) (hconv : GeodesicallyConvex C) (hInv : Invariant Γ C)
    (o : ℍ) (ho : o ∈ interior C) (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hAxis : range (conjugateAxis (conjugator γ hγ)) ⊆ frontier C)
    (hSide : ((conjugator γ hγ)⁻¹ • o).re < 0)
    (hCover : (imageDomain Γ C)ᶜ ⊆ OrbitSurface.projection Γ ''
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)))
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)))
    (a₀ a b b₀ : ℝ) (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (hab : a ≤ b) (hb : b ≤ b₀)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχBound : ∀ r, |χ r| ≤ 1)
    (hNear : ∀ r ≤ a, χ r = 1) (hFar : ∀ r ≥ b, χ r = 0)
    (M₁ M₂ : ℝ) (hM₁ : ∀ r, |deriv χ r| ≤ M₁) (hM₂ : ∀ r, |deriv (deriv χ) r| ≤ M₂)
    (ζ : ℝ → ℝ) (hζ : ContDiff ℝ 1 ζ) (hζa : ζ a₀ = 0) (hζb : ζ b₀ = 0)
    (K : ℝ) (hζbound : ∀ r ∈ Icc a₀ b₀, |ζ r| ≤ 1)
    (hDζbound : ∀ r ∈ Icc a₀ b₀, |deriv ζ r| ≤ K) (hζone : ∀ r ∈ Icc a b, ζ r = 1)
    {U : Set (ActualPDE.Surface Γ)}
    (hU : imageDomain Γ C ∪ OrbitSurface.projection Γ ''
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Icc (0 : ℝ) b ×ˢ Icc (0 : ℝ) 1)) ⊆ U)
    (u : ActualPDE.Surface Γ → ℂ) (hu : MemLp u 2 (OrbitSurface.area Γ))
    (hFix : ∀ x, actualFunnelRadialCutoff Γ γ hγ χ x • u x = u x)
    (d : ActualOperator.H Γ)
    (hGraph : (hu.toLp u,d) ∈ ActualOperator.closedDifferentialGraph Γ) :
    ∃ (p q : ℕ → ActualPDE.Surface Γ → ℂ)
      (hp : ∀ n, ActualPDE.IsSmoothSquareIntegrable Γ (p n))
      (hq : ∀ n, MemLp (q n) 2 (OrbitSurface.area Γ)),
      (∀ n, HasCompactSupport (p n)) ∧ (∀ n, tsupport (p n) ⊆ U) ∧
      (∀ n z, ActualPDE.positiveHyperbolicExpression Γ (p n) z = q n (OrbitSurface.projection Γ z)) ∧
      Tendsto (fun n => (hp n).2.toLp (p n)) atTop (𝓝 (hu.toLp u)) ∧
      Tendsto (fun n => (hq n).toLp (q n)) atTop (𝓝 d) := by
  let μ := OrbitSurface.area Γ
  let T := actualFunnelRadialCutoff Γ γ hγ χ
  let G := ActualOperator.closedDifferentialGraph Γ
  change (hu.toLp u,d) ∈ closure (ActualOperator.compactCoreGraph Γ : Set _) at hGraph
  obtain ⟨s,hs,hlim⟩ := mem_closure_iff_seq_limit.mp hGraph
  have hRaw (n : ℕ) := (compactCoreGraph_mem_iff Γ (s n)).mp (hs n)
  choose p q hp hq hc₀ hD hpEq hqEq using hRaw
  let P (n : ℕ) := (hp n).2.toLp (p n)
  let Q (n : ℕ) := (hq n).toLp (q n)
  have hPlim : Tendsto P atTop (𝓝 (hu.toLp u)) := by
    have h := continuous_fst.continuousAt.tendsto.comp hlim
    exact h.congr' (Eventually.of_forall fun n => (hpEq n).symm)
  have hQlim : Tendsto Q atTop (𝓝 d) := by
    have h := continuous_snd.continuousAt.tendsto.comp hlim
    exact h.congr' (Eventually.of_forall fun n => (hqEq n).symm)
  let w (n : ℕ) (x : ActualPDE.Surface Γ) := T x • p n x
  let A := 4*M₂^2 + 16*M₁^2*(1+4*K^2)
  let B := 2+16*M₁^2
  have hCut (n : ℕ) := actual_compact_radial_graph_cutoff_bound Γ C hconv hInv o ho γ hγ
    hAxis hSide hCover hinj (p n) (q n) (hp n) (hc₀ n) (hq n) (hD n)
    a₀ a b b₀ ha₀ ha hab hb χ hχ hχBound hNear hFar M₁ M₂ hM₁ hM₂
    ζ hζ hζa hζb K hζbound hDζbound hζone
  choose hw hwc s' hs' hDs' hGs' hBound using hCut
  let W (n : ℕ) := (hw n).2.toLp (w n)
  let S' (n : ℕ) := (hs' n).toLp (s' n)
  have hGP (n : ℕ) : (W n, S' n) ∈ G :=
    subset_closure (Submodule.subset_span (hGs' n))
  have hMulDiff (x y : ActualPDE.Surface Γ → ℂ)
      (hx : MemLp x 2 μ) (hy : MemLp y 2 μ)
      (hxT : MemLp (fun z => T z • x z) 2 μ)
      (hyT : MemLp (fun z => T z • y z) 2 μ)
      (hxyT : MemLp (fun z => T z • (x-y) z) 2 μ) :
      hxyT.toLp (fun z => T z • (x-y) z) =
        hxT.toLp (fun z => T z • x z) - hyT.toLp (fun z => T z • y z) := by
    rw [← MemLp.toLp_sub hxT hyT]
    apply MemLp.toLp_congr
    filter_upwards [] with z
    simp only [Pi.sub_apply, smul_sub]
  have hWdist (n : ℕ) : ‖W n - hu.toLp u‖ ≤ ‖P n - hu.toLp u‖ := by
    obtain ⟨hLp, hNorm⟩ := actual_funnel_radial_multiplier_L2 Γ γ hγ χ hχ.continuous.measurable
      hχBound hinj (p n-u) ((hp n).2.sub hu)
    have hUt : MemLp (fun x => T x • u x) 2 μ := by rw [funext hFix]; exact hu
    have hEq : hUt.toLp (fun x => T x • u x) = hu.toLp u :=
      MemLp.toLp_congr _ _ (Eventually.of_forall hFix)
    rw [hMulDiff (p n) u (hp n).2 hu (hw n).2 hUt hLp, hEq,
      MemLp.toLp_sub (hp n).2 hu] at hNorm
    exact hNorm
  have hWlim : Tendsto W atTop (𝓝 (hu.toLp u)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
      (fun _ => norm_nonneg _) hWdist (tendsto_iff_norm_sub_tendsto_zero.mp hPlim))
  have hPairDist (m n : ℕ) : ‖S' m - S' n‖ ^ 2 ≤ A * ‖P m-P n‖^2 + B * ‖Q m-Q n‖^2 := by
    let p' := p m - p n
    let q' := q m - q n
    have hp' : ActualPDE.IsSmoothSquareIntegrable Γ p' := by
      change ActualPDE.IsSmoothSquareIntegrable Γ (p m - p n)
      rw [sub_eq_add_neg, ← neg_one_smul ℂ (p n)]
      exact smoothSquareIntegrable_add Γ _ _ (hp m) (smoothSquareIntegrable_smul Γ (-1) _ (hp n))
    have hq' : MemLp q' 2 μ := (hq m).sub (hq n)
    have hpc' : HasCompactSupport p' := (hc₀ m).sub (hc₀ n)
    have hD' (z : ℍ) : ActualPDE.positiveHyperbolicExpression Γ p' z = q' (OrbitSurface.projection Γ z) := by
      have h := positiveHyperbolicExpression_add Γ (p m) ((-1:ℂ) • p n) (hp m)
        (smoothSquareIntegrable_smul Γ (-1) _ (hp n)) z
      rw [positiveHyperbolicExpression_smul Γ (-1) (p n) (hp n) z, hD m z, hD n z,
        neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
      exact h
    obtain ⟨hw',_,d',hd',_,hComp',hNorm'⟩ := actual_compact_radial_graph_cutoff_bound Γ C hconv hInv o ho γ hγ
      hAxis hSide hCover hinj p' q' hp' hpc' hq' hD' a₀ a b b₀ ha₀ ha hab hb χ hχ hχBound
      hNear hFar M₁ M₂ hM₁ hM₂ ζ hζ hζa hζb K hζbound hDζbound hζone
    have hGraph' : (W m-W n, hd'.toLp d') ∈ G := by
      rw [← hMulDiff (p m) (p n) (hp m).2 (hp n).2 (hw m).2 (hw n).2 hw'.2]
      exact subset_closure (Submodule.subset_span hComp')
    have he : S' m-S' n = hd'.toLp d' := by
      have hh := G.sub_mem (G.sub_mem (hGP m) (hGP n)) hGraph'
      have h0 := hG _ hh (by change W m-W n-(W m-W n)=0; exact sub_self _)
      exact sub_eq_zero.mp h0
    rw [he]
    have hP : hp'.2.toLp p' = P m-P n := MemLp.toLp_sub (hp m).2 (hp n).2
    have hQ : hq'.toLp q' = Q m-Q n := MemLp.toLp_sub (hq m) (hq n)
    rw [hP,hQ] at hNorm'
    exact hNorm'
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let K' := 1+A+B
  have hK' : 0 < K' := by dsimp only [K']; linarith
  have hK'A : A ≤ K'^2 := by dsimp only [K']; nlinarith [sq_nonneg (A+B)]
  have hK'B : B ≤ K'^2 := by dsimp only [K']; nlinarith [sq_nonneg (A+B)]
  have hLip (m n : ℕ) : ‖S' m-S' n‖ ≤ K' * (‖P m-P n‖+‖Q m-Q n‖) := by
    let x := ‖P m-P n‖
    let y := ‖Q m-Q n‖
    have hx : 0 ≤ x := norm_nonneg _
    have hy : 0 ≤ y := norm_nonneg _
    have hI := (hPairDist m n).trans (add_le_add
      (mul_le_mul_of_nonneg_right hK'A (sq_nonneg x))
      (mul_le_mul_of_nonneg_right hK'B (sq_nonneg y)))
    have hS : ‖S' m-S' n‖ ^ 2 ≤ (K'*(x+y))^2 := by
      rw [mul_pow]
      apply hI.trans
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith [mul_nonneg hx hy]
    by_contra! h
    exact (not_lt_of_ge hS) (pow_lt_pow_left₀ h (mul_nonneg hK'.le (add_nonneg hx hy)) (by decide : 2 ≠ 0))
  have hCau : CauchySeq S' := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let η := ε/(2*K')
    have hη : 0 < η := div_pos hε (mul_pos (by norm_num) hK')
    obtain ⟨np,hnp⟩ := Metric.cauchySeq_iff.mp hPlim.cauchySeq η hη
    obtain ⟨nq,hnq⟩ := Metric.cauchySeq_iff.mp hQlim.cauchySeq η hη
    refine ⟨max np nq,fun m hm n hn => ?_⟩
    have hp := hnp m (le_max_left _ _ |>.trans hm) n (le_max_left _ _ |>.trans hn)
    have hq := hnq m (le_max_right _ _ |>.trans hm) n (le_max_right _ _ |>.trans hn)
    rw [dist_eq_norm] at hp hq ⊢
    apply (hLip m n).trans_lt
    calc
      _ < K' * (η+η) := mul_lt_mul_of_pos_left (add_lt_add hp hq) hK'
      _ = ε := by dsimp only [η]; field_simp [hK'.ne']; ring
  obtain ⟨d₀,hd₀⟩ := cauchySeq_tendsto_of_complete hCau
  have hG₀ : (hu.toLp u,d₀) ∈ G := by
    apply (ActualOperator.compactCoreGraph Γ).isClosed_topologicalClosure.mem_of_tendsto
      (hWlim.prodMk_nhds hd₀)
    exact Eventually.of_forall hGP
  have hSame : d₀ = d := by
    have hh := G.sub_mem hG₀ hGraph
    have hz := hG _ hh (by change hu.toLp u-hu.toLp u=0; exact sub_self _)
    exact sub_eq_zero.mp hz
  refine ⟨w,s',hw,hs',hwc,?_,hDs',hWlim,hSame ▸ hd₀⟩
  intro n
  apply (actual_funnel_cutoff_support_subset Γ C hc hInv γ hγ hCover hinj (p n) b χ hFar).trans hU

end WP.V5.Spectral.FunnelModes
