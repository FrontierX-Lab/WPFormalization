import Papers.WP.Proof.Spectral.ClosedSurfaceNetLowCount.EigenFamilies

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Finset
open scoped NNReal ENNReal Topology
namespace WP.V5.Spectral.NetLowCount
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal

/-- Uniform finite eigenfamily bound, with full multiplicities. All energy,
span and injection facts are produced from actual PDE and actual L2 data. -/
theorem normal_finite_eigenfamily_bound (hLocal : UniformLocalAnalysisTarget)
    (hGreen : CompactConformalGreenTarget)
    (K eps : ℝ) (hK : 0 ≤ K) (heps : 0 < eps) :
    ∃ C s0 : ℝ, 0 < C ∧ 0 < s0 ∧
      ∀ (X : ProperPointedMeasured) [CompactSpace X] [ConnectedSpace X]
        (G : SmoothRealization X),
        (∀ i z, letI := G.charts
          z∈(G.atlas.chart i).target → |localCurvature G.weight i z| ≤ K) →
        (letI := G.charts; ENNReal.ofReal eps < globalInjectivityRadius G.weight) →
        ∀ s∈Ioc (0:ℝ) s0, ∀ (I : Type) [Fintype I] [DecidableEq I],
          ∀ (f : I→C(X,ℝ)) (lam : I→ℝ),
            (∀ i, IsSmoothRealFunction X G.toConformalRealization (f i)) →
            (∀ i x, positiveLaplacianValue X G.toConformalRealization (f i) x=lam i*f i x) →
            (∀ i, lam i ≤ s) →
            (∀ i j, (∫ x, f i x*f j x ∂X.measure)=if i=j then 1 else 0) →
            ((Fintype.card I-1:ℕ):ℝ) ≤ C*(X.measure univ).toReal*Real.sqrt s := by
  classical
  obtain ⟨C,s0,hC,hs0,h⟩ := normal_low_subspace_area_bound hLocal K eps hK heps
  refine ⟨C,s0,hC,hs0,?_⟩
  intro X _ _ G hcurv hinj s hs I _ _ f lam hf hEigen hLam hOrth
  let J := Fintype.linearCombination ℝ f
  have hJ : Function.Injective J := by
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm ?_ bot_le
    intro c hc
    change c=0
    have hzero : J c=0 := hc
    have hmass := orthonormal_combination_mass X f hOrth c
    change (∫ x, ((J c) x)^2 ∂X.measure)=∑ i : I, (c i)^2 at hmass
    rw [hzero] at hmass
    simp at hmass
    funext i
    have hi := Finset.single_le_sum (fun j (_:j∈(univ:Finset I)) => sq_nonneg (c j)) (mem_univ i)
    change c i=0
    nlinarith
  have hdim : Module.finrank ℝ (LinearMap.range J)=Fintype.card I := by
    rw [LinearMap.finrank_range_of_inj hJ,Module.finrank_fintype_fun_eq_card]
  have hSmooth (g : LinearMap.range J) : IsSmoothRealFunction X G.toConformalRealization g.val := by
    obtain ⟨c,hc⟩ := g.property
    rw [←hc]
    exact smooth_finite_combination X G.toConformalRealization f hf c
  have hlow (g : LinearMap.range J) :
      (∫ x, gradientPairDensity X G.toConformalRealization g.val g.val x ∂X.measure) ≤
        s*(∫ x, (g.val x)^2 ∂X.measure) := by
    obtain ⟨c,hc⟩ := g.property
    rw [←hc]
    change (∫ x, gradientPairDensity X G.toConformalRealization
      (Fintype.linearCombination ℝ f c) (Fintype.linearCombination ℝ f c) x ∂X.measure) ≤ _
    rw [eigen_combination_energy hGreen X G.toConformalRealization f hf lam hEigen hOrth c,
      orthonormal_combination_mass X f hOrth c,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hLam i) (sq_nonneg _))
  have hh := h X G hcurv hinj (LinearMap.range J) hSmooth s hs hlow
  simpa only [hdim] using hh

end WP.V5.Spectral.NetLowCount
