import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteIndexedNativeLeafAssembly

/-! The published finite contour comparison supplies the original
marked compact and full-area limits along any further-subsequence extraction. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Filter MeasureTheory ProbabilityTheory
open scoped Topology UpperHalfPlane unitInterval ProbabilityTheory

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.MeasuredGeometry WP.V5.Brownian WP.V5.Brownian.AnalyticClosure WP.V5.Brownian.TangentCoding

/-- The published Budd–Curien joint contour input from §§8.5–8.6,
(68) and Proposition 43, on the original strict finite WP source.
Along a further subsequence the contour heights converge, and the
finite leaf-grid proxy converges uniformly almost surely to the
pseudometric of the common Brownian code. The finite source index
`N + 1` in the formulas corresponds to Lean tree size `N`. -/
def BCFiniteCoupledLeafGridSources
    (F : ClassicalFiniteGeometrySource) (S : ProbabilityMeasure LifetimeLabelPaths) : Prop :=
  ∀ (sub : ℕ → ℕ), StrictMono sub →
    ∃ (further : ℕ → ℕ), StrictMono further ∧
      ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
        let _ := mΩ
        ∃ (Q : Measure Ω) (_hQ : IsProbabilityMeasure Q)
          (tree : ℕ → Ω → StrictFiniteTree 0) (code : Ω → LifetimeLabelPaths)
          (heightLimit : Ω → C(I,ℝ)),
          (∀ n, Measurable (tree n)) ∧ Measurable code ∧
          (∀ n, Q.map (tree n) = strictFiniteBCTreeLaw (sub (further n) + 1)) ∧
          Q.map code = S.toMeasure ∧
          (∀ᵐ w ∂Q, Tendsto (fun n => finiteNormalizedContourHeight (tree n w).val)
            atTop (𝓝 (heightLimit w))) ∧
          ∀ᵐ w ∂Q, Tendsto (fun n =>
            actualFiniteLeafPairProxyError F (sub (further n) + 1) (tree n w) (code w))
            atTop (𝓝 0)

/-- The BC height and proxy convergence supplies the physical geometry
and the conditional area/time coupling on each extracted strict sample. -/
theorem strictFiniteBCFurtherSubsequenceSources_of_coupled_leaf_grid
    (F : ClassicalFiniteGeometrySource) (S : ProbabilityMeasure LifetimeLabelPaths)
    (hBC : BCFiniteCoupledLeafGridSources F S) :
    StrictFiniteBCFurtherSubsequenceSources F S := by
  intro sub hSub
  obtain ⟨further,hFurther,Ω,mΩ,hData⟩ := hBC sub hSub
  let _ := mΩ
  obtain ⟨Q,hQ,tree,code,heightLimit,hTree,hCode,hTreeLaw,hCodeLaw,hHeight,hProxy⟩ := hData
  let _ := hQ
  let size := fun n => sub (further n) + 1
  have hSizes : Tendsto size atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (hSub.tendsto_atTop.comp hFurther.tendsto_atTop)
  have hInputs : StrictFiniteBCIndexedContourLeafInputs size F S (fun _ => Ω)
      (fun _ => Q) tree hTree :=
    actual_finite_BC_indexed_contour_inputs_of_coupled_leaf_grid Q size hSizes F S
      tree hTree (fun n _ => hTreeLaw n) (fun _ => code) (fun _ => hCode)
      (fun _ => hCodeLaw) heightLimit hHeight hProxy
  exact ⟨further,hFurther,fun _ => Ω,fun _ => mΩ,fun _ => Q,fun _ => hQ,
    tree,hTree,hTreeLaw,hInputs⟩

/-- The two original limits of (Y.13), using the same physical root and
full normalized area and the published further-subsequence input. -/
theorem actual_finite_marked_Y13_of_BC_coupled_leaf_grid_sources
    (F : ClassicalFiniteGeometrySource) (S : ProbabilityMeasure LifetimeLabelPaths)
    (hBC : BCFiniteCoupledLeafGridSources F S) :
    let V : ProbabilityMeasure (LifetimeLabelPaths × I) :=
      ⟨S.toMeasure.prod (volume : Measure I), inferInstance⟩
    let sphere := V.map (fun w =>
      toCompactGHP (originalMeasuredSphereLimitAt cWP actual_cWP_pos w.1 w.2))
    Tendsto (fun n : ℕ => finiteMarkedNormalizedCompactLaw F (n+1) (Nat.succ_pos n)) atTop
      (𝓝 sphere) ∧
    Tendsto (fun n : ℕ => finiteMarkedNormalizedFullGPLaw F (n+1) (Nat.succ_pos n)) atTop
      (𝓝 (sphere.map compactToCompleteFiniteGP)) :=
  actual_finite_marked_Y13_of_further_subsequence_sources F S
    (strictFiniteBCFurtherSubsequenceSources_of_coupled_leaf_grid F S hBC)

end WP.V5.Brownian.BC.WPQStarClassCoupling
