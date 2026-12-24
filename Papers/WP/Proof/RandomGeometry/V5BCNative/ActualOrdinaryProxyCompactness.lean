import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOrdinaryProxyInterpolation
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-! The genuine scaled finite distances are pathwise precompact on the
ordinary contour, before the limiting kernel is identified. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set Filter
open scoped Topology unitInterval

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry WPQStarClassCoupling FiniteWPAreaLaw
open WP.V5.Brownian.TangentCoding BoundedContinuousFunction

private theorem asymptotically_uniform_modulus_implies_uniform
    {X : Type*} [MetricSpace X] [CompactSpace X] (f : ℕ → C(X,ℝ))
    (h : ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ n in atTop, ∀ x y : X,
      dist x y < δ → dist (f n x) (f n y) < ε) :
    UniformEquicontinuous (fun n => (f n : X → ℝ)) := by
  apply Metric.uniformEquicontinuous_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hTail⟩ := h ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp hTail
  have hFinite : UniformEquicontinuous (fun n : Fin N => (f n.val : X → ℝ)) :=
    uniformEquicontinuous_finite.mpr fun n => CompactSpace.uniformContinuous_of_continuous (f n.val).continuous
  obtain ⟨r,hr,hHead⟩ := Metric.uniformEquicontinuous_iff.mp hFinite ε hε
  refine ⟨min δ r,lt_min hδ hr,fun x y hd n => ?_⟩
  by_cases hn : n < N
  · exact hHead x y (hd.trans_le (min_le_right _ _)) ⟨n,hn⟩
  · exact hN n (le_of_not_gt hn) x y (hd.trans_le (min_le_left _ _))

private theorem uniform_proxy_ascoli
    {X : Type*} [MetricSpace X] [CompactSpace X] (f : ℕ → C(X,ℝ))
    (h : UniformEquicontinuous (fun n => (f n : X → ℝ))) (M : ℝ) (hM : ∀ n, ‖f n‖ ≤ M) :
    IsCompact (closure (range f)) := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact X ℝ
  let g (n : ℕ) := e (f n)
  have hEq : UniformEquicontinuous ((↑) : range g → X → ℝ) := by
    apply Metric.uniformEquicontinuous_iff.mpr
    intro ε hε
    obtain ⟨r,hr,hOsc⟩ := Metric.uniformEquicontinuous_iff.mp h ε hε
    refine ⟨r,hr,fun x y hx z => ?_⟩
    obtain ⟨n,hn⟩ := z.property
    have h₁ := hOsc x y hx n
    change dist (z.val x) (z.val y) < ε
    rw [←hn]
    exact h₁
  have hBound (p : X →ᵇ ℝ) (x : X) (hp : p ∈ range g) :
      p x ∈ Icc (-M) M := by
    obtain ⟨i,rfl⟩ := hp
    have hb := ((f i).norm_coe_le_norm x).trans (hM i)
    change |f i x| ≤ M at hb
    exact abs_le.mp hb
  have hAscoli := BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc
    (range g) hBound hEq.equicontinuous
  have hImage := hAscoli.image e.symm.isometry.continuous
  have hRange : e.symm '' range g = range f := by
    ext p
    constructor
    · rintro ⟨_,⟨n,rfl⟩,rfl⟩
      exact ⟨n,(e.symm_apply_apply _).symm⟩
    · rintro ⟨n,rfl⟩
      exact ⟨g n,mem_range_self n,e.symm_apply_apply _⟩
  change IsCompact (e.symm '' closure (range g)) at hImage
  rw [show e.symm '' closure (range g) = closure (e.symm '' range g) from
    e.symm.toHomeomorph.image_closure _,hRange] at hImage
  exact hImage

private theorem eventual_norm_bound_gives_bound
    {X : Type*} [MetricSpace X] [CompactSpace X] (f : ℕ → C(X,ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ᶠ n in atTop, ‖f n‖ ≤ M) : ∃ B : ℝ, ∀ n, ‖f n‖ ≤ B := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let A := ∑ k ∈ Finset.range N, ‖f k‖
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨M+A,fun n => ?_⟩
  by_cases hn : n < N
  · have hB : ‖f n‖ ≤ A := Finset.single_le_sum (fun i _ => norm_nonneg (f i)) (Finset.mem_range.mpr hn)
    linarith only [hB,hM]
  · have := hN n (le_of_not_gt hn)
    linarith only [this,hA]

/-- Under the actual ordinary label limit, the Borel continuous
approximants to the finite physical distances have compact closed range.
The same deterministic source and full original scale are kept. -/
theorem actual_ordinary_proxy_continuous_precompact
    (F : ClassicalFiniteGeometrySource) (tree : ℕ → StrictFiniteTree 0)
    (hSize : Tendsto (fun n => (tree n).val.1.numLeaves) atTop atTop)
    (hGood : ∀ᶠ n in atTop, OriginalFiniteContourPathGood (tree n).val.1.numLeaves (tree n))
    (Z : C(ℝ,ℝ))
    (hLabels : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s : I,
      |(((tree n).val.1.numLeaves:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue (tree n) s-Z s| < ε) :
    IsCompact (closure (range (fun n => continuousActualOrdinaryProxyDistance F (tree n).val.1.numLeaves (tree n)))) := by
  let N (n : ℕ) := (tree n).val.1.numLeaves
  let a (n : ℕ) := ((N n:ℝ)+1)^(-(1/4:ℝ))
  let f (n : ℕ) := continuousActualOrdinaryProxyDistance F (N n) (tree n)
  let d (n : ℕ) (p : I×I) := a n*actualFiniteContourProxyDistance F (N n) (tree n) p.1 p.2
  let c : C(I×I,ℝ) := ⟨fun p => circleLabelCost 1 Z p.1 p.2,
    (continuous_circleLabelCost 1).comp (continuous_const.prodMk continuous_id)⟩
  have hR := actual_ordinary_proxy_interpolation_uniform_error F tree hSize hGood Z hLabels
  have hU : UniformEquicontinuous (fun n => (f n : (I×I) → ℝ)) := by
    apply asymptotically_uniform_modulus_implies_uniform f
    intro ε hε
    obtain ⟨r,hr,hMod⟩ := actual_ordinary_proxy_eventual_uniform_oscillation F tree hSize hGood Z hLabels
      (ε/4) (by positivity)
    refine ⟨r,hr,?_⟩
    filter_upwards [hMod,hR (ε/4) (by positivity)] with n hOsc hErr
    intro x y hx
    have h₁ := abs_sub_le (f n x) (d n x) (f n y)
    have h₂ := abs_sub_le (d n x) (d n y) (f n y)
    have h₃ := hOsc x y hx
    have h₄ : |f n x-d n x| < ε/4 := hErr x
    have h₅ : |d n y-f n y| < ε/4 := by
      rw [abs_sub_comm]
      exact hErr y
    rw [Real.dist_eq]
    linarith only [h₁,h₂,h₃,h₄,h₅,hε]
  let M := ‖c‖/2+4
  have hMp : 0 ≤ M := by dsimp [M]; positivity
  have hM : ∀ᶠ n in atTop, ‖f n‖ ≤ M := by
    filter_upwards [hGood,hLabels 1 zero_lt_one,hR 1 zero_lt_one,
      (scaled_original_proxy_log_error_tendsto N hSize).eventually (Iio_mem_nhds zero_lt_one)]
      with n hG hL hErr hScale
    apply (ContinuousMap.norm_le _ hMp).mpr
    intro p
    let τ := nearestLeafTime (actualFiniteContourLeafTimes (N n) (tree n))
    have hUp := actual_finite_ordinary_proxy_upper_at_nearest_leaves F (tree n) hG.1 Z Z.continuous
      1 zero_le_one p.1 p.2 (fun s => (hL s).le)
    change d n p ≤ c (τ p.1,τ p.2)/2+2*1+a n*(2*Real.log (N n:ℝ)+10) at hUp
    have hC : c (τ p.1,τ p.2) ≤ ‖c‖ := c.apply_le_norm _
    have hNpos : 0 < (N n:ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le hG.1)
    have hLog : Real.log (N n:ℝ) ≤ Real.log ((N n:ℝ)+1) :=
      Real.log_le_log hNpos (le_add_of_nonneg_right zero_le_one)
    have hLogNon : 0 ≤ Real.log ((N n:ℝ)+1) := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have ha : 0 ≤ a n := by dsimp [a]; positivity
    have hLmul := mul_le_mul_of_nonneg_left (show 2*Real.log (N n:ℝ)+10 ≤
      4*Real.log ((N n:ℝ)+1)+28 by linarith only [hLog,hLogNon]) ha
    have hS : a n*(4*Real.log ((N n:ℝ)+1)+28) < 1 := hScale
    have hE := abs_lt.mp (show |f n p-d n p| < 1 from hErr p)
    have hNon : 0 ≤ d n p := by
      have hD : 0 ≤ actualFiniteContourProxyDistance F (N n) (tree n) p.1 p.2 := by
        let t := tree n
        let _ : DiscreteTopology (finiteStrictLift F t).group :=
          WP.V5.Stage1.CoherentLift.classicalLift_discrete _ (finiteCofiniteGroup F t).val.property.2
        unfold actualFiniteContourProxyDistance
        refine Real.sInf_nonneg ?_
        rintro _ ⟨_,_,_,_,rfl⟩
        exact dist_nonneg
      exact mul_nonneg ha hD
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by dsimp [M]; linarith only [hE.1,hNon,norm_nonneg c],
      by dsimp [M]; linarith only [hE.2,hUp,hC,hLmul,hS]⟩
  obtain ⟨b,hb⟩ := eventual_norm_bound_gives_bound f M hMp hM
  exact uniform_proxy_ascoli f hU b hb

/-- A further subsequence of the literal finite proxies converges
uniformly to a continuous ordinary kernel on the same actual trees. -/
theorem actual_ordinary_proxy_has_uniform_subsequence
    (F : ClassicalFiniteGeometrySource) (tree : ℕ → StrictFiniteTree 0)
    (hSize : Tendsto (fun n => (tree n).val.1.numLeaves) atTop atTop)
    (hGood : ∀ᶠ n in atTop, OriginalFiniteContourPathGood (tree n).val.1.numLeaves (tree n))
    (Z : C(ℝ,ℝ))
    (hLabels : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s : I,
      |(((tree n).val.1.numLeaves:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue (tree n) s-Z s| < ε) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ D : C(I×I,ℝ),
      ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ p : I×I,
        |(((tree (k n)).val.1.numLeaves:ℝ)+1)^(-(1/4:ℝ))*
          actualFiniteContourProxyDistance F (tree (k n)).val.1.numLeaves (tree (k n)) p.1 p.2-D p| < ε := by
  let N (n : ℕ) := (tree n).val.1.numLeaves
  let f (n : ℕ) := continuousActualOrdinaryProxyDistance F (N n) (tree n)
  have hC := actual_ordinary_proxy_continuous_precompact F tree hSize hGood Z hLabels
  obtain ⟨D,_,k,hk,hLim⟩ := IsCompact.tendsto_subseq hC (fun n => subset_closure (mem_range_self n))
  refine ⟨k,hk,D,fun ε hε => ?_⟩
  have hh := half_pos hε
  have hRaw := (hk.tendsto_atTop).eventually
    (actual_ordinary_proxy_interpolation_uniform_error F tree hSize hGood Z hLabels (ε/2) hh)
  filter_upwards [hRaw,Metric.tendsto_nhds.mp hLim (ε/2) hh] with n hn hL
  intro p
  have hP : |f (k n) p-D p| < ε/2 := by
    rw [←Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist p).trans_lt hL
  have hR := hn p
  rw [abs_sub_comm] at hR
  exact (abs_sub_le _ (f (k n) p) _).trans_lt (by linarith only [hP,hR])

end WP.V5.Brownian.BC
