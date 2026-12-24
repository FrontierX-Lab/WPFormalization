import Papers.WP.Proof.Spectral.NormalWeakH1.FrameApprox
import Papers.WP.Proof.Spectral.ClosedSurfaceNetLowCount.NormalEigen

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Finset
open scoped Topology
namespace WP.V5.Spectral.NormalWeakH1
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal WP.V5.Spectral.NetLowCount

/-- Exact representative of finite synthesis in the SAME actual L2. -/
theorem lp_synthesis_ae {I M : Type*} [Fintype I] [MeasurableSpace M]
    (mu : Measure M) (f : I→M→ℝ) (hm : ∀ i, MemLp (f i) 2 mu)
    (c : EuclideanSpace ℝ I) :
    (finiteSynthesis (fun i=>(hm i).toLp (f i)) c : M→ℝ) =ᵐ[mu]
      fun x=>∑ i : I, c i*f i x := by
  rw [finiteSynthesis_apply]
  apply (Lp.coeFn_finsetSum univ (fun i=>c i • (hm i).toLp (f i))).trans
  have hi (i : I) : (((c i • (hm i).toLp (f i)) : Lp ℝ 2 mu) : M→ℝ) =ᵐ[mu] (fun x=>c i*f i x) := by
    filter_upwards [Lp.coeFn_smul (c i) ((hm i).toLp (f i)), (hm i).coeFn_toLp] with x hx hy
    simpa only [Pi.smul_apply,smul_eq_mul,hy] using hx
  have hh : (∑ i : I, (((c i • (hm i).toLp (f i)) : Lp ℝ 2 mu) : M→ℝ)) =ᵐ[mu]
      (∑ i : I, (fun x=>c i*f i x)) := eventuallyEq_sum (fun i _=>hi i)
  simpa only [Filter.EventuallyEq,Finset.sum_apply] using hh

theorem lp_synthesis_norm_sq {I M : Type*} [Fintype I] [MeasurableSpace M]
    (mu : Measure M) (f : I→M→ℝ) (hm : ∀ i, MemLp (f i) 2 mu)
    (c : EuclideanSpace ℝ I) :
    ‖finiteSynthesis (fun i=>(hm i).toLp (f i)) c‖^2 =
      ∫ x, (∑ i : I, c i*f i x)^2 ∂mu := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [lp_synthesis_ae mu f hm c] with x hx
  rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,hx]

/-- Continuous functions are mapped to the same class as their MemLp proof. -/
theorem continuous_toLp_eq (X : ProperPointedMeasured) [CompactSpace X]
    (f : C(X,ℝ)) (hm : MemLp f 2 X.measure) :
    ContinuousMap.toLp 2 X.measure ℝ f=hm.toLp f := by
  apply Lp.ext
  exact (ContinuousMap.coeFn_toLp X.measure f).trans hm.coeFn_toLp.symm

/-- SAME smooth functions, SAME actual L2 synthesis. -/
theorem smooth_mass_synthesis {I : Type*} [Fintype I]
    (X : ProperPointedMeasured) [CompactSpace X] (f : I→C(X,ℝ))
    (hm : ∀ i, MemLp (f i) 2 X.measure) (c : EuclideanSpace ℝ I) :
    ContinuousMap.toLp 2 X.measure ℝ (finiteSynthesis f c)=
      finiteSynthesis (fun i=>(hm i).toLp (f i)) c := by
  simp only [finiteSynthesis_apply,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [continuous_toLp_eq X (f i) (hm i)]

/-- The original finite combination, with no renumbering/reselection. -/
theorem smooth_synthesis_eq {I : Type*} [Fintype I]
    (X : ProperPointedMeasured) [CompactSpace X] (f : I→C(X,ℝ)) (c : EuclideanSpace ℝ I) :
    finiteSynthesis f c=Fintype.linearCombination ℝ f c.ofLp := by
  rw [finiteSynthesis_apply,Fintype.linearCombination_apply]

/-- Both actual coordinate components obey the identical linear combination. -/
theorem smooth_component_synthesis {I : Type*} [Fintype I]
    (X : ProperPointedMeasured) [CompactSpace X] (G : ConformalRealization X)
    (f : I→C(X,ℝ)) (hf : ∀ i, IsSmoothRealFunction X G (f i))
    (c : EuclideanSpace ℝ I) (p : X) :
    weakComponent X G (strongChartX X G (finiteSynthesis f c)) p =
      ∑ i : I, c i*weakComponent X G (strongChartX X G (f i)) p := by
  let := G.charts
  rw [smooth_synthesis_eq X f c]
  dsimp only [weakComponent,strongChartX,planePoint]
  simp only [Complex.eta,chart_derivative_finite_combination X G f hf]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The second component uses exactly the same first-chart frame. -/
theorem smooth_component_synthesis_y {I : Type*} [Fintype I]
    (X : ProperPointedMeasured) [CompactSpace X] (G : ConformalRealization X)
    (f : I→C(X,ℝ)) (hf : ∀ i, IsSmoothRealFunction X G (f i))
    (c : EuclideanSpace ℝ I) (p : X) :
    weakComponent X G (strongChartY X G (finiteSynthesis f c)) p =
      ∑ i : I, c i*weakComponent X G (strongChartY X G (f i)) p := by
  let := G.charts
  rw [smooth_synthesis_eq X f c]
  dsimp only [weakComponent,strongChartY,planePoint]
  simp only [Complex.eta,chart_derivative_finite_combination X G f hf]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem finiteSynthesis_map {I H K : Type*} [Fintype I]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (L : H→L[ℝ]K) (v : I→H) (c : EuclideanSpace ℝ I) :
    L (finiteSynthesis v c)=finiteSynthesis (fun i=>L (v i)) c := by
  simp only [finiteSynthesis_apply,map_sum,map_smul]

theorem gradient_synthesis_pair {I : Type*} [Fintype I]
    (X : ProperPointedMeasured) (a b : I→SurfaceL2 X) (c : EuclideanSpace ℝ I) :
    finiteSynthesis (fun i=>gradientLpPair X (a i) (b i)) c =
      gradientLpPair X (finiteSynthesis a c) (finiteSynthesis b c) := by
  apply PiLp.ext
  intro j
  fin_cases j
  · change (finiteSynthesis (fun i=>gradientLpPair X (a i) (b i)) c).ofLp 0 = finiteSynthesis a c
    simpa only [gradientLpPair,PiLp.toLp_apply,Matrix.cons_val_zero,PiLp.proj_apply] using
      (finiteSynthesis_map (PiLp.proj 2 (fun _ : Fin 2=>SurfaceL2 X) 0)
        (fun i=>gradientLpPair X (a i) (b i)) c)
  · change (finiteSynthesis (fun i=>gradientLpPair X (a i) (b i)) c).ofLp 1 = finiteSynthesis b c
    simpa only [gradientLpPair,PiLp.toLp_apply,Matrix.cons_val_one,Matrix.cons_val_zero,PiLp.proj_apply] using
      (finiteSynthesis_map (PiLp.proj 2 (fun _ : Fin 2=>SurfaceL2 X) 1)
        (fun i=>gradientLpPair X (a i) (b i)) c)

/-- The gradient norm is the original tensor-energy integral of the SAME
raw smooth linear combination. No alternate eigenfunctions are selected. -/
theorem smooth_energy_synthesis {I : Type*} [Fintype I]
    (X : ProperPointedMeasured) [CompactSpace X] (G : ConformalRealization X)
    (f : I→C(X,ℝ)) (hf : ∀ i, IsSmoothRealFunction X G (f i))
    (hx : ∀ i, MemLp (weakComponent X G (strongChartX X G (f i))) 2 X.measure)
    (hy : ∀ i, MemLp (weakComponent X G (strongChartY X G (f i))) 2 X.measure)
    (c : EuclideanSpace ℝ I) :
    ‖finiteSynthesis (fun i=>smoothGradientColumn X G (f i) (hx i) (hy i)) c‖^2 =
      ∫ x, gradientPairDensity X G (finiteSynthesis f c) (finiteSynthesis f c) x ∂X.measure := by
  let ax := fun i=>weakComponent X G (strongChartX X G (f i))
  let ay := fun i=>weakComponent X G (strongChartY X G (f i))
  have hax : MemLp (fun x=>∑ i : I, c i*ax i x) 2 X.measure :=
    memLp_finsetSum _ (fun i _=>(hx i).const_mul (c i))
  have hay : MemLp (fun x=>∑ i : I, c i*ay i x) 2 X.measure :=
    memLp_finsetSum _ (fun i _=>(hy i).const_mul (c i))
  unfold smoothGradientColumn
  rw [gradient_synthesis_pair,gradientLpPair_norm_sq,
    lp_synthesis_norm_sq X.measure ax hx c,lp_synthesis_norm_sq X.measure ay hy c,
    ←integral_add hax.integrable_sq hay.integrable_sq]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [←smooth_component_synthesis X G f hf c x,
    ←smooth_component_synthesis_y X G f hf c x]
  exact strong_energy_density X G (finiteSynthesis f c) x |>.symm


/-- The mass norm is likewise exactly the original integral. -/
theorem smooth_mass_norm_sq {I : Type*} [Fintype I]
    (X : ProperPointedMeasured) [CompactSpace X] (f : I→C(X,ℝ))
    (hm : ∀ i, MemLp (f i) 2 X.measure) (c : EuclideanSpace ℝ I) :
    ‖finiteSynthesis (fun i=>(hm i).toLp (f i)) c‖^2 =
      ∫ x, ((finiteSynthesis f c) x)^2 ∂X.measure := by
  rw [lp_synthesis_norm_sq]
  congr 1
  funext x
  simp only [finiteSynthesis_apply,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]

/-- Actual L2 injection forces injection of the identical smooth functions. -/
theorem smooth_synthesis_injective {I : Type*} [Fintype I]
    (X : ProperPointedMeasured) [CompactSpace X] (f : I→C(X,ℝ))
    (hm : ∀ i, MemLp (f i) 2 X.measure)
    (h : Function.Injective (finiteSynthesis (fun i=>(hm i).toLp (f i)))) :
    Function.Injective (finiteSynthesis f) := by
  intro c d hcd
  apply h
  rw [←smooth_mass_synthesis X f hm c,←smooth_mass_synthesis X f hm d,hcd]

/-- The SAME smooth span has the exact original finite dimension. -/
theorem smooth_span_finrank {I : Type*} [Fintype I]
    (X : ProperPointedMeasured) [CompactSpace X] (f : I→C(X,ℝ))
    (hm : ∀ i, MemLp (f i) 2 X.measure)
    (h : Function.Injective (finiteSynthesis (fun i=>(hm i).toLp (f i)))) :
    Module.finrank ℝ (LinearMap.range (finiteSynthesis f).toLinearMap)=Fintype.card I := by
  rw [LinearMap.finrank_range_of_inj (smooth_synthesis_injective X f hm h),finrank_euclideanSpace]

end WP.V5.Spectral.NormalWeakH1
