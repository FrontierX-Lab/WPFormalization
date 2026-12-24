import Papers.WP.Proof.Spectral.ClosedSurfaceNetLowCount.FiniteCount

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Finset
open scoped NNReal ENNReal Topology Manifold ContDiff
namespace WP.V5.Spectral.NetLowCount
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal

theorem smooth_real_const (X : ProperPointedMeasured) (G : ConformalRealization X) (a : ℝ) :
    IsSmoothRealFunction X G (fun _=>a) := by
  refine ⟨continuous_const,?_⟩
  intro i
  exact contDiffOn_const

theorem positiveLaplacian_const (X : ProperPointedMeasured) (G : ConformalRealization X) (a : ℝ) (p : X) :
    positiveLaplacianValue X G (fun _=>a) p=0 := by
  let := G.charts
  let j := chartIndex G.atlas p
  let z := (G.atlas.chart j) p
  change -(fderiv ℝ (fun q : ℂ => fderiv ℝ (fun _ : ℂ => a) q (1:ℂ)) z (1:ℂ) +
    fderiv ℝ (fun q : ℂ => fderiv ℝ (fun _ : ℂ => a) q Complex.I) z Complex.I) /
      pointWeight G.weight p = 0
  simp only [fderiv_const_apply,_root_.zero_apply,add_zero,neg_zero,zero_div]

theorem gradient_const_left (X : ProperPointedMeasured) (G : ConformalRealization X)
    (f : X→ℝ) (a : ℝ) (p : X) : gradientPairDensity X G (fun _=>a) f p=0 := by
  simp [gradientPairDensity,realChartDerivative]

/-- Positive actual eigenfunctions have zero actual mean, by Green. -/
theorem positive_eigenfunction_mean_zero (hGreen : CompactConformalGreenTarget)
    (X : ProperPointedMeasured) [CompactSpace X] (G : ConformalRealization X)
    (f : C(X,ℝ)) (hf : IsSmoothRealFunction X G f) (lam : ℝ) (hlam : 0 < lam)
    (hEigen : ∀ x, positiveLaplacianValue X G f x=lam*f x) :
    (∫ x, f x ∂X.measure)=0 := by
  have hg := (hGreen X G (fun _=>(1:ℝ)) f (smooth_real_const X G 1) hf).2.2
  simp only [gradient_const_left,integral_zero,one_mul] at hg
  have hh : lam*(∫ x, f x ∂X.measure)=0 := by
    rw [←integral_const_mul]
    exact (integral_congr_ae (ae_of_all _ fun x => hEigen x)).symm.trans hg.symm
  exact (mul_eq_zero.mp hh).resolve_left hlam.ne'

/-- The SAME family automatically acquires its normalized constant mode;
the output counts positive eigenfunctions, with no additive constant. -/
theorem normal_positive_eigenfamily_bound (hLocal : UniformLocalAnalysisTarget)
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
            (∀ i, lam i∈Ioc (0:ℝ) s) →
            (∀ i j, (∫ x, f i x*f j x ∂X.measure)=if i=j then 1 else 0) →
            (Fintype.card I:ℝ) ≤ C*(X.measure univ).toReal*Real.sqrt s := by
  classical
  obtain ⟨C,s0,hC,hs0,h⟩ := normal_finite_eigenfamily_bound hLocal hGreen K eps hK heps
  obtain ⟨r,a,V,A,B,D,hr,ha,hV,hA,hB,hgeometry⟩ := normal_local_constants hLocal K eps hK heps
  refine ⟨C,s0,hC,hs0,?_⟩
  intro X _ _ G hcurv hinj s hs I _ _ f lam hf hEigen hLam hOrth
  have hopen := (hgeometry X G hcurv hinj).1
  let : X.measure.IsOpenPosMeasure := hopen
  have hm : 0 < (X.measure univ).toReal := ENNReal.toReal_pos
    (isOpen_univ.measure_pos X.measure ⟨X.root,mem_univ _⟩).ne' (measure_ne_top _ _)
  let alpha := (Real.sqrt (X.measure univ).toReal)⁻¹
  have hmean (i : I) : (∫ x, f i x ∂X.measure)=0 :=
    positive_eigenfunction_mean_zero hGreen X G.toConformalRealization (f i) (hf i) (lam i) (hLam i).1 (hEigen i)
  let F : Option I→C(X,ℝ) := fun i => match i with
    | none => ContinuousMap.const X alpha
    | some j => f j
  let L : Option I→ℝ := fun i => match i with |none=>0|some j=>lam j
  have hF (i : Option I) : IsSmoothRealFunction X G.toConformalRealization (F i) := by
    cases i with
    | none => exact smooth_real_const X G.toConformalRealization alpha
    | some j => exact hf j
  have hE (i : Option I) (x : X) :
      positiveLaplacianValue X G.toConformalRealization (F i) x=L i*F i x := by
    cases i with
    | none =>
      change positiveLaplacianValue X G.toConformalRealization (fun _=>alpha) x=0*alpha
      rw [positiveLaplacian_const,zero_mul]
    | some j => exact hEigen j x
  have hL (i : Option I) : L i ≤ s := by cases i with |none=>exact hs.1.le|some j=>exact (hLam j).2
  have hO (i j : Option I) : (∫ x, F i x*F j x ∂X.measure)=if i=j then 1 else 0 := by
    cases i with
    | none =>
      cases j with
      | none =>
        simp only [F,ContinuousMap.const_apply,integral_const,smul_eq_mul,
          measureReal_def,ite_true]
        dsimp [alpha]
        have hsqrt := Real.sq_sqrt hm.le
        have hn : Real.sqrt (X.measure univ).toReal ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
        field_simp
        nlinarith
      | some j => simp [F,integral_const_mul,hmean j]
    | some i =>
      cases j with
      | none => simp [F,integral_mul_const,hmean i]
      | some j => simpa only [F,Option.some.injEq] using hOrth i j
  have hh := h X G hcurv hinj s hs (Option I) F L hF hE hL hO
  simpa only [Fintype.card_option,Nat.add_sub_cancel] using hh

end WP.V5.Spectral.NetLowCount
