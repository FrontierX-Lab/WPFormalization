import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPSourceIntrinsicChart
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPFlatAngleMeasure
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPOpenMeasureGlue
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPGenericFreeCover
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPRealizesLabelledCode
import Papers.WP.Proof.Local.WeilPetersson.MarkedChartSection

/-! One original strict shape and one nonroot cusp permutation give a
measurable physical WP chart carrying its exact original angle measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ENNReal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Brownian.BC.Geometry
open WP.External WP.External.HyperbolicPacking

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot OpeningHead

universe u v w

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H₀ : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H₀}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}

private theorem actual_finite_wp_fixed_marking_geometry {s : Shape} {x y : Coordinates s}
    {hs : WP.Stable 0 (s.numLeaves + 2)} (W : ClassicalWPTypeSource B 0 (s.numLeaves + 2) hs)
    (hx : StrictAdmissible 0 s x) (hy : StrictAdmissible 0 s y)
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    (E : Deck W.reference.val ≃* Deck (openingOldReference R.val).val)
    (ρ : MarkedRepresentation W.referencePeripheral) (hE : ∀ d, ρ.val.hom d = (E d : PSL2))
    (p : Equiv.Perm (Fin s.numLeaves))
    (hL : ∀ j, IsConj (E (W.referencePeripheral.generator j))
      (R.val.cusps.peripheral.generator (labelMap s.numLeaves p j))) :
    let t : StrictFiniteTree 0 := ⟨⟨s,y⟩,hy⟩
    let S := actualFiniteWPNormalizedRealization t
    let ρy := actualFiniteWPSourceFixedMarkedShape hx hy R S E ρ hE
    ActualFiniteWPLabelledCodeGeometry W actualFiniteWPNormalizedGeometrySource
      (W.q (toMarkedClass ρy)) ⟨t,rfl⟩ p := by
  intro t S ρy
  let Λ := (openingOldReference S.val).val
  obtain ⟨hRange,hCusp⟩ := actual_finite_wp_source_fixed_marked_shape_geometry hx hy R S E ρ hE
    (actualFiniteCuspLabelEquiv s.numLeaves p) hL
  obtain ⟨a,ha,hLabel⟩ := W.sameSource ρy
  refine ⟨a,?_,fun j => ?_⟩
  · ext g
    constructor
    · rintro ⟨d,hd,rfl⟩
      change a * d * a⁻¹ ∈ Deck Λ
      exact hRange ▸ (ha d).mp hd
    · intro hg
      refine ⟨a⁻¹ * g * a,(ha _).mpr ?_,?_⟩
      · have e : a * (a⁻¹ * g * a) * a⁻¹ = g := by group
        rw [e,hRange]
        exact hg
      · change a * (a⁻¹ * g * a) * a⁻¹ = g
        group
  · obtain ⟨d,hd⟩ := hLabel j
    obtain ⟨b,hb⟩ := hCusp j
    let δ : Deck Λ := ⟨ρy.val.hom d,hRange ▸ ⟨d,rfl⟩⟩
    refine ⟨δ*b,?_⟩
    change a * ((W.sourceCusps (W.moduli (toUnmarkedClass ρy))).peripheral.generator j : PSL2) *
        a⁻¹ =
      ((δ*b : Deck Λ) : PSL2) * (S.val.cusps.peripheral.generator
        (actualFiniteCuspLabelEquiv s.numLeaves p j) : PSL2) * (((δ*b : Deck Λ) : PSL2)⁻¹)
    rw [hd,hb,Subgroup.coe_mul]
    change _ = (ρy.val.hom d * (b : PSL2)) * _ * (ρy.val.hom d * (b : PSL2))⁻¹
    group

private theorem actual_finite_wp_shape_cuff_count (s : Shape) :
    pantsDimension 0 (s.numLeaves + 2) = s.numNodes := by
  have h : s.numLeaves = s.numNodes + 1 := by
    induction s with
    | nil => rfl
    | node a l r hl hr => simp only [BinaryTree.numLeaves,BinaryTree.numNodes,hl,hr]; omega
  simp only [pantsDimension]
  omega

set_option maxHeartbeats 2500000 in
-- Marked inverse, distinct source labels, and free measured neighborhoods are patched in one shape.
/-- A fixed labelled original strict shape has exactly its finite angle
cell as the proposed WP chart measure, including the factor of two per cubic. -/
theorem exists_actual_finite_wp_measured_shape_chart (s : Shape)
    {hs : WP.Stable 0 (s.numLeaves + 2)}
    (W : ClassicalWPTypeSource B 0 (s.numLeaves + 2) hs) (hN : 2 ≤ s.numLeaves)
    (p : Equiv.Perm (Fin s.numLeaves)) (x : Coordinates s) (hx : StrictAdmissible 0 s x) :
    let U : Set (Coordinates s) := {y | StrictAdmissible 0 s y}
    ∃ φ : Coordinates s → G.Moduli 0 (s.numLeaves + 2) (fun _ => 0),
      Measurable φ ∧ InjOn φ U ∧ MeasurableSet (φ '' U) ∧
      (∀ y (hy : StrictAdmissible 0 s y),
        ActualFiniteWPLabelledCodeGeometry W actualFiniteWPNormalizedGeometrySource
          (φ y) ⟨⟨⟨s,y⟩,hy⟩,rfl⟩ p) ∧
      (cellMeasure 0 s).map φ =
        ((2 : ℝ≥0∞)^s.numNodes)⁻¹ •
          (G.wpMeasure 0 (s.numLeaves + 2) (fun _ => 0)).restrict (φ '' U) := by
  intro U
  classical
  let R := actualFiniteWPNormalizedRealization ⟨⟨s,x⟩,hx⟩
  obtain ⟨E,ρ,hE,hL⟩ := exists_actual_finite_wp_reference_marking_reindexed R.val W
    (actualFiniteCuspLabelEquiv s.numLeaves p)
  obtain ⟨F,f,hμ,hChart⟩ := exists_actual_finite_wp_source_intrinsic_chart hx R hN E ρ hE W.fn
  let L := actualFiniteWPLogPairFlat s
  let r := L ∘ bcFiniteForestLogLambdaRatios s
  let Ω := r '' U
  let f₀ := f ∘ L.symm
  let S (y : Coordinates s) (hy : StrictAdmissible 0 s y) :=
    actualFiniteWPNormalizedRealization ⟨⟨s,y⟩,hy⟩
  let σ (y : Coordinates s) (hy : StrictAdmissible 0 s y) :=
    actualFiniteWPSourceFixedMarkedShape hx hy R (S y hy) E ρ hE
  have hShape (y : Coordinates s) (hy : StrictAdmissible 0 s y) :
      f₀ (r y) = (F.chart (toMarkedClass (σ y hy))).val := by
    simpa only [f₀,r,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply] using
      (hChart y hy (S y hy)).1.symm
  have hΩ : IsOpen Ω := by
    change IsOpen ((L ∘ bcFiniteForestLogLambdaRatios s) '' U)
    rw [Set.image_comp]
    exact L.toHomeomorph.isOpenMap _ (isOpen_actual_finite_shape_log_ratios s)
  have hf₀ : ContinuousOn f₀ Ω := by
    rintro z ⟨y,hy,rfl⟩
    obtain ⟨H,K,V,ε,hH,hSrc,_⟩ := (hChart y hy (S y hy)).2
    change (H : _ → _) = f₀ at hH
    rw [←hH]
    exact (H.continuousAt hSrc).continuousWithinAt
  let a₀ := (F.chart (toMarkedClass ρ)).val
  let f₁ := Ω.piecewise f₀ (fun _ => a₀)
  have hf₁ : Measurable f₁ :=
    hf₀.measurable_piecewise continuous_const.continuousOn hΩ.measurableSet
  have hfEq (z : _) (hz : z ∈ Ω) : f₁ z = f₀ z :=
    Set.piecewise_eq_of_mem Ω f₀ (fun _ => a₀) hz
  have hF₁ (z : _) : f₁ z ∈ fnPositiveCone 0 (s.numLeaves + 2) := by
    by_cases hz : z ∈ Ω
    · rw [hfEq z hz]
      obtain ⟨y,hy,rfl⟩ := hz
      rw [hShape y hy]
      exact (F.chart (toMarkedClass (σ y hy))).property
    · rw [show f₁ z = a₀ from Set.piecewise_eq_of_notMem Ω f₀ (fun _ => a₀) hz]
      exact (F.chart (toMarkedClass ρ)).property
  let m (z : _) := F.chart.symm ⟨f₁ z,hF₁ z⟩
  let φ := W.q ∘ m
  have hm : Measurable m := F.chart.symm.continuous.measurable.comp
    (hf₁.subtype_mk : Measurable (fun z =>
      (⟨f₁ z,hF₁ z⟩ : PositiveFNDomain 0 (s.numLeaves + 2))))
  have hφ : Measurable φ := W.q_measurable.comp hm
  have hmChart (z : _) (hz : z ∈ Ω) : (F.chart (m z)).val = f₀ z := by
    rw [show F.chart (m z) = ⟨f₁ z,hF₁ z⟩ from F.chart.apply_symm_apply _]
    exact hfEq z hz
  have hσ (y : Coordinates s) (hy : StrictAdmissible 0 s y) : m (r y) = toMarkedClass (σ y hy) := by
    apply F.chart.injective
    apply Subtype.ext
    rw [hmChart _ ⟨y,hy,rfl⟩,hShape y hy]
  have hGeometry (y : Coordinates s) (hy : StrictAdmissible 0 s y) :
      ActualFiniteWPLabelledCodeGeometry W actualFiniteWPNormalizedGeometrySource
        (φ (r y)) ⟨⟨⟨s,y⟩,hy⟩,rfl⟩ p := by
    change ActualFiniteWPLabelledCodeGeometry W actualFiniteWPNormalizedGeometrySource
      (W.q (m (r y))) _ _
    rw [hσ y hy]
    exact actual_finite_wp_fixed_marking_geometry W hx hy R E ρ hE p hL
  have hi : InjOn φ Ω := by
    rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ he
    have hGeo := hGeometry z hz
    rw [←he] at hGeo
    have hEq := (actual_finite_wp_labelled_code_unique W actualFiniteWPNormalizedGeometrySource
      (φ (r y)) hN (hGeometry y hy) hGeo).1
    have hyz : y = z := eq_of_heq (Sigma.mk.inj_iff.mp
      (congrArg (fun t => t.val.val) hEq)).2
    exact congrArg r hyz
  let _ : MeasurableSpace.CountablySeparated (UnmarkedClass W.referencePeripheral) :=
    countablySeparated_unmarked_of_charts W.referencePeripheral W.markingAction W.fn W.moduli
      W.charts
  have hImg (V : Set _) (hV : MeasurableSet V) (hSub : V ⊆ Ω) : MeasurableSet (φ '' V) := by
    have h := hV.image_of_measurable_injOn (W.moduli.symm.measurable.comp hφ)
      (fun _ ha _ hb he => hi (hSub ha) (hSub hb) (W.moduli.symm.injective he))
    have hm : W.moduli '' ((W.moduli.symm ∘ φ) '' V) = φ '' V := by
      rw [Set.image_image]
      exact image_congr (fun _ _ => W.moduli.apply_symm_apply _)
    rw [←hm]
    exact W.moduli.measurableEmbedding.measurableSet_image.mpr h
  have hmCont : ContinuousOn m Ω := by
    have h₁ : ContinuousOn f₁ Ω := hf₀.congr (fun z hz => hfEq z hz)
    apply F.chart.symm.continuous.comp_continuousOn
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_induced_rng.mpr (continuousOn_iff_continuous_domRestrict.mp h₁)
  let c : ℝ≥0∞ := (2 : ℝ≥0∞)^s.numNodes
  let μ := G.wpMeasure 0 (s.numLeaves + 2) (fun _ => 0)
  let e : (Fin (pantsDimension 0 (s.numLeaves+2)) ⊕ Fin (pantsDimension 0 (s.numLeaves+2))) ≃
      Fin 2 × Fin s.numNodes :=
    Fintype.equivOfCardEq (by simp [actual_finite_wp_shape_cuff_count,two_mul])
  have hLoc (z : _) (hz : z ∈ Ω) : ∃ O : Set _, IsOpen O ∧ z ∈ O ∧ O ⊆ Ω ∧
      MeasurableSet (φ '' O) ∧ (volume.restrict O).map φ = (c⁻¹ • μ).restrict (φ '' O) := by
    have hz' := hz
    obtain ⟨y,hy,he⟩ := hz'
    have hSt : actualStabilizer W.referencePeripheral W.markingAction (m z) = ⊥ := by
      rw [←he,hσ y hy]
      exact actual_finite_wp_marked_lift_free_of_labelled_match W
        actualFiniteWPNormalizedGeometrySource hN (σ y hy) ⟨⟨⟨s,y⟩,hy⟩,rfl⟩ p
        (by simpa only [φ,Function.comp_apply,hσ y hy] using hGeometry y hy)
    obtain ⟨V,hV,hzV,hVImg,hVInj,hVMeasure⟩ :=
      actual_wp_exists_measured_free_neighborhood W (m z) hSt
    obtain ⟨H,K,J,ε,hH,hSrc,hTgt,hD,hI,hSpeed,hPair⟩ := (hChart y hy (S y hy)).2
    change r y ∈ H.source at hSrc
    rw [he] at hSrc
    let O := (Ω ∩ m ⁻¹' V) ∩ H.source
    have hO : IsOpen O :=
      (hmCont.isOpen_inter_preimage hΩ hV).inter H.open_source
    have hzO : z ∈ O := ⟨⟨hz,hzV⟩,hSrc⟩
    have hOO : O ⊆ Ω := fun _ h => h.1.1
    have hOImg := hImg O hO.measurableSet hOO
    refine ⟨O,hO,hzO,hOO,hOImg,?_⟩
    let S₀ : Set (MarkedClass W.referencePeripheral) := {m | (F.chart m).val ∈ H '' O}
    have hHPoint (w : _) (hw : w ∈ O) : (F.chart (m w)).val = H w := by
      rw [hmChart w (hOO hw),hH]
    have hImage : m '' O = S₀ := by
      ext t
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact ⟨w,hw,(hHPoint w hw).symm⟩
      · rintro ⟨w,hw,he⟩
        refine ⟨w,hw,F.chart.injective (Subtype.ext ?_)⟩
        exact (hHPoint w hw).trans he
    have hS₀V : S₀ ⊆ V := by
      rw [←hImage]
      rintro _ ⟨w,hw,rfl⟩
      exact hw.1.2
    have hS₀I : W.q '' S₀ = φ '' O := by rw [←hImage,Set.image_image]; rfl
    have hS₀ : IsOpen S₀ := by
      apply IsOpen.preimage
      · exact continuous_subtype_val.comp F.chart.continuous
      · exact (H.isOpen_image_iff_of_subset_source fun _ h => h.2).2 hO
    have hMark := actual_finite_wp_marked_local_density F s e H O hO (fun _ h => h.2)
      (fun w hw i => (hHPoint w hw) ▸ (F.chart (m w)).property i) (by
        rintro w hw
        obtain ⟨b,hb,he⟩ := hOO hw
        obtain ⟨K,G,J,ε,hK,hS,hT,hD,hI,hJ,hP⟩ := (hChart b hb (S b hb)).2
        change r b ∈ K.source at hS
        rw [he] at hS
        refine ⟨K,G,J,ε,hH.trans hK.symm,hS,?_,hJ,hP⟩
        rw [←he,hH]
        exact hI)
    change ((markedFNMeasure F).restrict S₀).map (fun m => H.symm (F.chart m).val) =
      c • volume.restrict O at hMark
    rw [hμ] at hMark
    have hUn := actual_finite_wp_restrict_measured_free_chart W hS₀V
      (hS₀I ▸ hOImg) hVInj hVMeasure
    have hΨ :
        ContinuousOn (fun m => H.symm (F.chart m).val) S₀ := by
      apply H.symm.continuousOn.comp (continuous_subtype_val.comp F.chart.continuous).continuousOn
      rintro m ⟨z,hz,he⟩
      change (F.chart m).val ∈ H.target
      rw [←he]
      exact H.map_source hz.2
    have hCompose (m₀ : MarkedClass W.referencePeripheral) (hm₀ : m₀ ∈ S₀) :
        φ (H.symm (F.chart m₀).val) = W.q m₀ := by
      obtain ⟨w,hw,he⟩ := hm₀
      rw [←he,H.left_inv hw.2]
      exact congrArg W.q (F.chart.injective (Subtype.ext ((hHPoint w hw).trans he)))
    have hP := actual_finite_wp_unmarked_local_density W (volume.restrict O) c
      (by simp [c]) (by simp [c]) hS₀.measurableSet _ φ
      (hΨ.aemeasurable hS₀.measurableSet) hφ hCompose hMark hUn
    rwa [hS₀I,←Measure.restrict_smul] at hP
  have hAll := actual_finite_wp_map_restrict_of_open_local_density volume (c⁻¹ • μ) Ω φ hφ hi
    (hImg Ω hΩ.measurableSet Subset.rfl) hLoc
  refine ⟨φ ∘ r,hφ.comp ((actual_finite_wp_log_pair_flat_measurePreserving s).measurable.comp
    (measurable_bc_finite_forest_log_lambda_ratios s)),?_,?_,hGeometry,?_⟩
  · intro y hy z hz hEq
    change φ (r y) = φ (r z) at hEq
    have hGeom := hGeometry z hz
    rw [←hEq] at hGeom
    have hTree := (actual_finite_wp_labelled_code_unique W actualFiniteWPNormalizedGeometrySource
      (φ (r y)) hN (hGeometry y hy) hGeom).1
    exact eq_of_heq (Sigma.mk.inj_iff.mp (congrArg (fun t => t.val.val) hTree)).2
  · rw [Set.image_comp]
    exact hImg Ω hΩ.measurableSet Subset.rfl
  · rw [←Measure.map_map hφ ((actual_finite_wp_log_pair_flat_measurePreserving s).measurable.comp
      (measurable_bc_finite_forest_log_lambda_ratios s)),
      actual_finite_wp_flat_log_ratio_pushforward]
    change (volume.restrict Ω).map φ = c⁻¹ • μ.restrict ((φ ∘ r) '' U)
    rw [Set.image_comp]
    rw [Measure.restrict_smul] at hAll
    exact hAll

end WP.V5.Brownian.BC.FiniteForestGeometry
