import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.CLGPlaneTailReadout
import Papers.WP.Proof.Probability.OriginalRadialWienerFutureMinimum
import Papers.WP.Proof.Probability.UniformMinimumDensity
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.MapComap

/-! The exact conditional density of the exterior minimum on the original
two independent Wiener branches with their original compact histories. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Set MeasureTheory ProbabilityTheory Function WP.Probability.Wiener
open scoped NNReal ENNReal ProbabilityTheory

namespace WP.V5.Brownian.TangentCoding

private abbrev Ω := RadialWienerCoordinates
private abbrev P := radialWienerCoordinatesLaw
private abbrev History (s : ℝ≥0) := Fin 3 → C(Iic s, ℝ)

private def history (s : ℝ≥0) (B : Ω) : History s := fun i => wienerPast s (B i)

private theorem measurable_history (s : ℝ≥0) : Measurable (history s) :=
  measurable_pi_iff.mpr fun i => (measurable_wienerPast s).comp (measurable_pi_apply i)

private def height (s : ℝ≥0) (X : History s) : ℝ≥0 :=
  ‖radialWienerPastEndpoint 0 s X‖₊

private theorem measurable_height (s : ℝ≥0) : Measurable (height s) := by
  unfold height radialWienerPastEndpoint
  apply Measurable.nnnorm
  apply measurable_const.add
  apply (PiLp.continuous_toLp _ _).measurable.comp
  exact measurable_pi_iff.mpr fun i =>
    ((ContinuousMap.measurable_eval (⟨s,mem_Iic.mpr le_rfl⟩ : Iic s)).comp (measurable_pi_apply i)).sub
    ((ContinuousMap.measurable_eval (⟨0,mem_Iic.mpr zero_le⟩ : Iic s)).comp (measurable_pi_apply i))

private def tailMinimum (s : ℝ≥0) (B : Ω) : ℝ := sInf (radialWiener B '' Ici s)

private theorem measurable_tailMinimum (s : ℝ≥0) : Measurable (tailMinimum s) := by
  apply measurable_of_Iio
  intro z
  let D : Set C(ℝ≥0,ℝ) := ⋂ t : Ici s, {f | z ≤ f t.val}
  have hD : MeasurableSet D :=
    (isClosed_iInter fun t => isClosed_le continuous_const (by fun_prop)).measurableSet
  have hEq : tailMinimum s ⁻¹' Iio z = (radialWiener ⁻¹' D)ᶜ := by
    ext B
    have hSet : (radialWiener B '' Ici s).Nonempty := ⟨radialWiener B s,s,self_mem_Ici,rfl⟩
    have hBound : BddBelow (radialWiener B '' Ici s) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨t,_,rfl⟩
      exact radialWiener_nonneg B t
    have h : z ≤ tailMinimum s B ↔ ∀ t : Ici s, z ≤ radialWiener B t.val := by
      refine ⟨fun h t => h.trans (csInf_le hBound ⟨t.val,t.property,rfl⟩), ?_⟩
      intro h
      apply le_csInf hSet
      rintro _ ⟨t,ht,rfl⟩
      exact h ⟨t,ht⟩
    simp only [mem_preimage, mem_Iio, mem_compl_iff, D, mem_iInter, mem_ofPred_eq, ← h, not_le]
  rw [hEq]
  exact (hD.preimage measurable_radialWiener).compl

private theorem ae_positive_history_height (s : ℝ≥0) (hs : 0 < s) :
    ∀ᵐ X ∂P.map (history s), 0 < height s X := by
  have hS : MeasurableSet {X | 0 < height s X} :=
    measurableSet_lt measurable_const (measurable_height s)
  apply (ae_map_iff (measurable_history s).aemeasurable hS).2
  have hAC : P.map (fun B => radialWiener B s) ≪ volume.restrict (Ioi (0:ℝ)) := by
    rw [original_radialWiener_entrance s hs]
    exact withDensity_absolutelyContinuous _ _
  have hRadius : ∀ᵐ y ∂P.map (fun B => radialWiener B s), y ∈ Ioi (0:ℝ) :=
    hAC.ae_le (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [ae_of_ae_map ((ContinuousMap.measurable_eval s).comp
    measurable_radialWiener).aemeasurable hRadius] with B hB
  have hEq : (height s (history s B) : ℝ) = radialWiener B s := by
    change ‖(0:EuclideanSpace ℝ (Fin 3))+originalWienerVector s B‖ =
      ‖originalWienerVector s B‖
    rw [zero_add]
  change 0 < radialWiener B s at hB
  apply NNReal.coe_lt_coe.mp
  change (0:ℝ) < (height s (history s B):ℝ)
  rwa [hEq]

private def uniformWeight (r : ℝ≥0) (z : ℝ) : ℝ≥0∞ :=
  (Icc 0 (r:ℝ)).indicator (fun _ => ((r⁻¹ : ℝ≥0) : ℝ≥0∞)) z

private theorem measurable_uniformWeight : Measurable (uncurry uniformWeight) := by
  let S : Set (ℝ≥0 × ℝ) := {p | 0 ≤ p.2 ∧ p.2 ≤ (p.1:ℝ)}
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (NNReal.continuous_coe.measurable.comp measurable_fst))
  let f (p : ℝ≥0 × ℝ) : ℝ≥0∞ := ((p.1⁻¹ : ℝ≥0) : ℝ≥0∞)
  have hf : Measurable f := by unfold f; fun_prop
  have h : uncurry uniformWeight = S.indicator f := by
    funext p
    change (Icc 0 (p.1:ℝ)).indicator
        (fun _ : ℝ => ((p.1⁻¹ : ℝ≥0) : ℝ≥0∞)) p.2 = S.indicator f p
    by_cases hp : p ∈ S
    · have ht : p.2 ∈ Icc 0 (p.1:ℝ) := hp
      simp only [indicator_of_mem ht, indicator_of_mem hp, f]
    · have ht : p.2 ∉ Icc 0 (p.1:ℝ) := hp
      simp only [indicator_of_notMem ht, indicator_of_notMem hp]
  rw [h]
  exact hf.indicator hS

private def uniformKernel : Kernel ℝ≥0 ℝ :=
  (Kernel.const ℝ≥0 (volume : Measure ℝ)).withDensity uniformWeight

private instance : IsSFiniteKernel uniformKernel :=
  Kernel.IsSFiniteKernel.withDensity _ fun r z => by
    by_cases h : z ∈ Icc 0 (r:ℝ)
    · simp [uniformWeight, h]
    · simp [uniformWeight, h]

private theorem uniformKernel_apply_of_pos (r : ℝ≥0) (hr : 0 < r) :
    uniformKernel r = (ENNReal.ofReal (r:ℝ))⁻¹ • volume.restrict (Icc 0 (r:ℝ)) := by
  rw [uniformKernel, Kernel.withDensity_apply _ measurable_uniformWeight, Kernel.const_apply]
  change volume.withDensity ((Icc 0 (r:ℝ)).indicator (fun _ : ℝ => ((r⁻¹ : ℝ≥0):ℝ≥0∞))) = _
  rw [withDensity_indicator measurableSet_Icc,
    withDensity_const, ENNReal.ofReal_coe_nnreal, ENNReal.coe_inv hr.ne']

private def cutKernel (s : ℝ≥0) : Kernel (History s) ℝ :=
  uniformKernel.comap (height s) (measurable_height s)

private instance (s : ℝ≥0) : IsSFiniteKernel (cutKernel s) := by unfold cutKernel; infer_instance

private def cutRead (s : ℝ≥0) (B : Ω) := (history s B, tailMinimum s B)

private theorem measurable_cutRead (s : ℝ≥0) : Measurable (cutRead s) :=
  (measurable_history s).prodMk (measurable_tailMinimum s)

/-- The single-branch conditional uniform law as a full Borel kernel. -/
private theorem cutRead_law (s : ℝ≥0) (hs : 0 < s) :
    P.map (cutRead s) = (P.map (history s)) ⊗ₘ cutKernel s := by
  let ν := P.map (history s)
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_history s).aemeasurable).2 inferInstance
  refine Measure.ext fun E hE => ?_
  let f : History s × ℝ → ℝ≥0∞ := E.indicator 1
  have hf : Measurable f := measurable_const.indicator hE
  rw [← lintegral_indicator_one hE, ← lintegral_indicator_one hE, lintegral_map hf (measurable_cutRead s),
    Measure.lintegral_compProd hf]
  calc
    _ = ∫⁻ X, ∫⁻ y, f (X,y) ∂((ENNReal.ofReal (height s X : ℝ))⁻¹ •
        volume.restrict (Icc 0 (height s X : ℝ))) ∂ν :=
      radialWiener_futureMinimum_lintegral s hs f hf
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_positive_history_height s hs] with X hX
      rw [cutKernel, Kernel.comap_apply, uniformKernel_apply_of_pos _ hX]

private theorem measurable_rearrange_test
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (f : (A × ℝ) × (B × ℝ) → ℝ≥0∞) (hf : Measurable f) (a : A) :
    Measurable (fun p : (ℝ × B) × ℝ => f ((a,p.1.1),(p.1.2,p.2))) := by
  have h₁ : Measurable (fun p : (ℝ × B) × ℝ => (a,p.1.1)) :=
    measurable_const.prodMk measurable_fst.fst
  have h₂ : Measurable (fun p : (ℝ × B) × ℝ => (p.1.2,p.2)) :=
    measurable_fst.snd.prodMk measurable_snd
  exact hf.comp (h₁.prodMk h₂)

private theorem lintegral_product_compProd
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [SFinite μ] (ν : Measure B) [SFinite ν]
    (κ : Kernel A ℝ) [IsSFiniteKernel κ] (η : Kernel B ℝ) [IsSFiniteKernel η]
    (f : (A × ℝ) × (B × ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f p ∂(μ ⊗ₘ κ).prod (ν ⊗ₘ η)) =
      ∫⁻ a, ∫⁻ b, ∫⁻ p, f ((a,p.1),(b,p.2)) ∂(κ a).prod (η b) ∂ν ∂μ := by
  let G (p : A × ℝ) := ∫⁻ q, f (p,q) ∂(ν ⊗ₘ η)
  have hG : Measurable G := hf.lintegral_prod_right'
  rw [lintegral_prod f hf.aemeasurable, Measure.lintegral_compProd hG]
  apply lintegral_congr
  intro a
  let g (p : ℝ × B) := ∫⁻ v, f ((a,p.1),(p.2,v)) ∂η p.2
  let J : Kernel (ℝ × B) ℝ := η.comap (Prod.snd : ℝ × B → B) measurable_snd
  have hJF : Measurable (fun p : (ℝ × B) × ℝ => f ((a,p.1.1),(p.1.2,p.2))) :=
    measurable_rearrange_test f hf a
  have hg : Measurable g :=
    Measurable.lintegral_kernel_prod_right' (κ := J) hJF
  calc
    (∫⁻ u, G (a,u) ∂κ a) = ∫⁻ u, ∫⁻ b, g (u,b) ∂ν ∂κ a := by
      apply lintegral_congr
      intro u
      have hF : Measurable (fun q : B × ℝ => f ((a,u),q)) :=
        hf.comp (measurable_const.prodMk measurable_id)
      exact Measure.lintegral_compProd hF
    _ = ∫⁻ b, ∫⁻ u, g (u,b) ∂κ a ∂ν := lintegral_lintegral_swap hg.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro b
      have hF : Measurable (fun p : ℝ × ℝ => f ((a,p.1),(b,p.2))) :=
        hf.comp ((measurable_const.prodMk measurable_fst).prodMk
          (measurable_const.prodMk measurable_snd))
      exact (lintegral_prod (μ := κ a) (ν := η b)
        (fun p : ℝ × ℝ => f ((a,p.1),(b,p.2))) hF.aemeasurable).symm

private def outerDensity (x y : ℝ) (z : ℝ) : ℝ≥0∞ :=
  (Ioo 0 (min x y)).indicator (fun w => ENNReal.ofReal ((x+y-2*w)/(x*y))) z

/-- The original two-sided Wiener exterior minimum has the printed
Curien–Le Gall plane-side density conditional on its two compact Wiener
histories. The two outer paths and their joint minimum use the same
original product sample throughout. -/
theorem clgPlaneRadialWiener_tailMinimum_lintegral (a b : ℝ≥0) (ha : 0 < a) (hb : 0 < b)
    (φ : (History a × History b) × ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ B, φ ((history a B.1,history b B.2),
      sInf ((planeRadialWiener B : ℝ → ℝ) '' (Iic (-(b:ℝ)) ∪ Ici (a:ℝ)))) ∂P.prod P) =
      ∫⁻ X, ∫⁻ Y, ∫⁻ z, φ ((X,Y),z) ∂volume.withDensity
        (outerDensity (height a X:ℝ) (height b Y:ℝ))
        ∂P.map (history b) ∂P.map (history a) := by
  let μ := P.map (history a)
  let ν := P.map (history b)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_history a).aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_history b).aemeasurable).2 inferInstance
  let f (p : (History a × ℝ) × (History b × ℝ)) := φ ((p.1.1,p.2.1),min p.1.2 p.2.2)
  have hf : Measurable f := hφ.comp
    ((measurable_fst.fst.prodMk measurable_snd.fst).prodMk
      (measurable_fst.snd.min measurable_snd.snd))
  let A := Prod.map (cutRead a) (cutRead b)
  have hA : Measurable A := (measurable_cutRead a).prodMap (measurable_cutRead b)
  have hMap : (P.prod P).map A = (μ ⊗ₘ cutKernel a).prod (ν ⊗ₘ cutKernel b) := by
    rw [← Measure.map_prod_map _ _ (measurable_cutRead a) (measurable_cutRead b),
      cutRead_law a ha, cutRead_law b hb]
  calc
    _ = ∫⁻ B, f (A B) ∂P.prod P := by
      apply lintegral_congr
      intro B
      rw [clgPlaneRadialWiener_tailMinimum_eq B a b]
      rfl
    _ = ∫⁻ p, f p ∂(μ ⊗ₘ cutKernel a).prod (ν ⊗ₘ cutKernel b) := by
      rw [← hMap]
      exact (lintegral_map hf hA).symm
    _ = ∫⁻ X, ∫⁻ Y, ∫⁻ p, f ((X,p.1),(Y,p.2))
        ∂((cutKernel a) X).prod ((cutKernel b) Y) ∂ν ∂μ :=
      lintegral_product_compProd μ ν (cutKernel a) (cutKernel b) f hf
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_positive_history_height a ha] with X hX
      apply lintegral_congr_ae
      filter_upwards [ae_positive_history_height b hb] with Y hY
      have hTest : Measurable (fun z => φ ((X,Y),z)) :=
        hφ.comp (measurable_const.prodMk measurable_id)
      have hM : Measurable (fun p : ℝ × ℝ => min p.1 p.2) := measurable_fst.min measurable_snd
      have hK : (((cutKernel a) X).prod ((cutKernel b) Y)).map (fun p : ℝ × ℝ => min p.1 p.2) =
          volume.withDensity (outerDensity (height a X:ℝ) (height b Y:ℝ)) := by
        rw [cutKernel, cutKernel, Kernel.comap_apply, Kernel.comap_apply,
          uniformKernel_apply_of_pos _ hX, uniformKernel_apply_of_pos _ hY]
        exact map_min_independent_uniformIntervals _ _
          (by exact_mod_cast hX) (by exact_mod_cast hY)
      rw [← hK]
      exact (lintegral_map hTest hM).symm

end WP.V5.Brownian.TangentCoding
