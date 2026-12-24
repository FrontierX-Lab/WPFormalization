import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteGridFromOriginalProxy
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualProxyFromWeakCodingLimits
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualProxyFromCodingLimits
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourCodingScale

/-! The original finite Y.13 leaf-grid comparison from the ordinary
height and label weak law in Budd–Curien Theorem 24. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1400000

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology unitInterval

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry WPQStarClassCoupling FiniteWPAreaLaw
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Brownian.TangentCoding WP.V5.Brownian.AnalyticClosure WP.External WP.External.HyperbolicPacking

universe u v w
variable {P₀ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P₀}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {B : SourceBundle A hc} {F : ClassicalFiniteGeometrySource}

/-- On the original finite WP surface law and unchanged normalized
snake, the observed joint height and label weak law supplies the entire
further-subsequence leaf-grid comparison. The physical proxy limit
and its identification with the Brownian chain are derived internally. -/
theorem bcFiniteCoupledLeafGridSources_of_published_coding_weak
    (U : ClassicalWPSource B) (hRelabel : WP.V5.CuspOpening.ClassicalWPPhysicalCuspRelabeling U)
    (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
    (dict : ∀ k, ClassicalFiniteWPDictionary B (k+1) (hs k) (U.typeData 0 ((k+1)+2) (hs k)) F)
    (hPublished : PublishedBrownianMinimumDistanceLaw)
    (hInterior : ∀ᵐ e ∂normalizedExcursionRadialBridgeLaw.toMeasure,
      (∀ x ∈ Ioo (0:I) 1, 0 < e x) ∧
      (∀ i j : I, i ∈ Ioo (0:I) 1 → j ∈ Ioo (0:I) 1 → i ≠ j →
        IsLocalMin (fun u : I => e u) i → IsLocalMin (fun u : I => e u) j → e i ≠ e j))
    (hWeak :
      let _ : MeasurableSpace C(I,ℝ) := borel C(I,ℝ)
      let E (code : LifetimeLabelPaths) := originalBCContourHeightScale • code.1
      let Z (code : LifetimeLabelPaths) := (2*cWP) • code.2
      Tendsto (fun n : ℕ => (strictFiniteBCTreeProbability (n+1) (Nat.succ_pos n)).map
        (actualOrdinaryContourCodingObservation (n+1))) atTop
          (𝓝 (normalizedFiniteSnakeLaw.map (ordinaryContourCodingLimit E Z)))) :
    BCFiniteCoupledLeafGridSources F normalizedFiniteSnakeLaw := by
  let a := originalBCContourHeightScale
  have ha : 0 < a := originalBCContourHeightScale_pos
  apply bcFiniteCoupledLeafGridSources_of_original_joint_limits U hRelabel hs dict hPublished a ha
  intro sub hSub
  let size (n : ℕ) := sub n + 1
  have hPos (n : ℕ) : 0 < size n := Nat.succ_pos _
  have hSize : Tendsto size atTop atTop := (tendsto_add_atTop_nat 1).comp hSub.tendsto_atTop
  let E (code : LifetimeLabelPaths) := a • code.1
  let Z (code : LifetimeLabelPaths) := (2*cWP) • code.2
  have hE : Measurable E := (continuous_const_smul a).measurable.comp measurable_fst
  have hZ : Measurable Z := (continuous_const_smul (2*cWP)).measurable.comp measurable_snd
  let _ : MeasurableSpace C(I,ℝ) := borel C(I,ℝ)
  have hWeakSub : Tendsto (fun n => (strictFiniteBCTreeProbability (size n) (hPos n)).map
      (actualOrdinaryContourCodingObservation (size n))) atTop
        (𝓝 (normalizedFiniteSnakeLaw.map (ordinaryContourCodingLimit E Z))) :=
    hWeak.comp hSub.tendsto_atTop
  obtain ⟨Ω,mΩ,hData⟩ := exists_actual_ordinary_uniform_coding_limits_of_observed_weak
    normalizedFiniteSnakeLaw size hPos E Z hE hZ hWeakSub
  let _ := mΩ
  obtain ⟨Q,tree,code,hTree,hCode,hTreeLaw,hCodeLaw,hHeight,hLabel⟩ := hData
  obtain ⟨further,hFurther,Ω',mΩ',hJoint⟩ := exists_actual_ordinary_proxy_joint_limits
    F Q normalizedFiniteSnakeLaw size hSize hPos tree hTree hTreeLaw code hCode hCodeLaw
    E Z hE hZ hHeight hLabel
  let _ := mΩ'
  obtain ⟨Q',hQ',tree',code',D,hTree',hCode',hTreeLaw',hCodeLaw',hD,hHeight',hLabel',hProxy⟩ := hJoint
  let _ := hQ'
  have hProfile := ae_actual_scaled_excursion_interior_of_code Q' code' hCode' hCodeLaw' a ha hInterior
  exact ⟨further,hFurther,Ω',mΩ',Q',hQ',tree',code',D,hTree',hCode',hTreeLaw',hCodeLaw',hD,
    hProfile,hHeight',hLabel',hProxy⟩

end WP.V5.Brownian.BC
