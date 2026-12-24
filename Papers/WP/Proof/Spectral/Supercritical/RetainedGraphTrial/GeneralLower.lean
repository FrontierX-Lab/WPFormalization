import Papers.WP.Proof.Spectral.Supercritical.RetainedGraphTrial.NativeCopy
import Papers.WP.Proof.Spectral.Supercritical.NativeRetainedStar.RootLeaves
import Papers.WP.Proof.Spectral.Supercritical.ActualLowSpaceJ.Positive
import Papers.WP.Proof.Spectral.Supercritical.PointPrefix.Identity
import Papers.WP.Proof.Spectral.Supercritical.ComplexStarLowCount.ComplexStarConstantLowSpace
import Papers.WP.Proof.Geometry.ActualGraphTrialMinmax.ActualGraphMinmaxCount
import Papers.WP.Proof.Geometry.ActualGraphTrialExactEnergy.ActualGraphExactEnergy
import Papers.WP.Proof.Spectral.Supercritical.RetainedGraphTrial.FiniteGraph
import Papers.WP.Proof.Spectral.Supercritical.ActualRetainedMeanMass.Native
import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualCoreBaseline
import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualStarTrialCellMass
import Papers.WP.Proof.Spectral.Supercritical.OriginalCollarEnergy.Original

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.Stage1.RetainedGraphTrial
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.Critical WP.V5.DenseGeometry WP.V5.Stage1.ActualLowSpaceJ WP.V5.Spectral.ComplexStar WP.V5.Spectral.SupercriticalStar WP.RandomGeometry WP.V5.Stage1.RetainedCapBudget WP.V5.Stage1.NativeRetainedStar WP.V5.Stage1.ActualCoreMean WP.V5.Stage1.ActualRetainedMeanMass WP.V5.Stage1.OriginalCollarEnergy WP.V5.Stage1.FermiCollar WP.V5.Stage1.OriginalNativeSidePairs WP.V5.Stage1.ActualNativeCoreTrace WP.V5.Stage1.OriginalNativeMassPartition WP.V5.Stage1.OriginalNativeBoundarySlots MeasureTheory Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _=>0))
  (κ : Fin k→H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))
local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance generalLowerDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance generalLowerFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀



private theorem original_retained_trial_physical_lengths_lt
    (b : ℝ) (hb : ∀ i, H.length (κ i) < b) :
    ∀ c ∈ F, Classes.length l.group c < b := by
  intro c hc'
  obtain ⟨d,hd,rfl⟩:=Finset.mem_map.mp hc'
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hd
  change Classes.length l.group (primitiveEquiv (B).surface hc (B).curves l
    (A.primitiveEquiv g n X (κ i)))<b
  rw [primitiveEquiv_length,A.length_eq]
  exact hb i


private theorem retained_root_leaf_copy_geometry
    (p : Fin (T.cut o).components → ℍ)
    (side : Fin k → Finset (Fin (T.cut o).components))
    (hside : ∀ i, (T.cut o).IsSide i (side i)) (hgen : ∀ i, (T.cut o).SideGenus (side i) 0)
    (root : Fin (T.cut o).components) (hrootpos : 0 < (T.cut o).genus root)
    (b tau : ℝ)
    (hiso : ∀ i ∈ retainedSourceEdges A T AC o X κ l p side
      (actualTrimmedAmbient l.group F b) b tau, side i = {PlanarCut.childEnd (T.cut o) side i}) :
    let E := retainedSourceEdges A T AC o X κ l p side (actualTrimmedAmbient l.group F b) b tau
    let leaf := fun j : Fin E.card => PlanarCut.childEnd (T.cut o) side (selectedEdge E j)
    (∀ i ∈ E, (T.cut o).internalEdges (side i) = ∅) ∧ Function.Injective leaf ∧
      (∀ j, leaf j ≠ root) := by
  intro E leaf
  have hint (i : Fin k) (hi : i ∈ E) : (T.cut o).internalEdges (side i) = ∅ := by
    have hcard := PlanarCut.internal_card_add_one (T.cut o) (T.cut_connected o)
      (fun j => ⟨side j, hside j⟩) (side i) (hside i).2.2.2.1
    have hs : (side i).card = 1 := by rw [hiso i hi, Finset.card_singleton]
    exact Finset.card_eq_zero.mp (by omega)
  have hinj : Function.Injective leaf := by
    intro i j hij
    apply selectedEdge_injective E
    by_contra hne
    apply RootLeafIsolation.distinct_sides_ne (T.cut o) (selectedEdge E i) (selectedEdge E j)
      (side (selectedEdge E i)) (side (selectedEdge E j)) (hside _) (hside _) hne
    rw [hiso _ (selectedEdge_mem E i), hiso _ (selectedEdge_mem E j)]
    exact congrArg (fun v : Fin (T.cut o).components => ({v} : Finset _)) hij
  have hroot : ∀j : Fin E.card,leaf j≠root:=by
    intro j he
    have hn:=PlanarCut.root_not_mem_planar_side (T.cut o) (T.cut_connected o)
      (fun i=>⟨side i,hside i⟩) root hrootpos (selectedEdge E j) _ (hside _) (hgen _)
    exact hn (he ▸ (PlanarCut.child_mem_parent_not (T.cut o) side hside (selectedEdge E j)).1)
  exact ⟨hint,hinj,hroot⟩


/-- The original retained-star trial map into the same actual ambient
L² space. It copies the root value to the contracted cores and uses the
primitive radial harmonic interpolation on the original collars. -/
def actualOriginalRetainedHarmonicTrialMap
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) = (R c).point '' intrinsicInterior (R c).model)
    (side : Fin k → Finset (Fin (T.cut o).components)) (b tau : ℝ)
    (hb : ∀ i, H.length (κ i) < b) :
    (Option (Fin (retainedSourceEdges A T AC o X κ l p side
      (actualTrimmedAmbient l.group F b) b tau).card) → ℂ) →ₗ[ℂ]
      Lp ℂ 2 (OrbitSurface.area l.group) :=
  (actualPhysicalGraphTrialMap l.group F HS HD (source_lift_finite_area (B).surface hc l) b
    (original_retained_trial_physical_lengths_lt A T AC X κ l b hb)).comp
      (retainedFactoryCopy A T AC Cuts o X κ hκ l p hp hY side b tau)

/-- The same original cut and retained star give a genuinely injective
harmonic trial with exact weak energy and at least the original star mass. -/
theorem actual_original_retained_harmonic_trial_energy_mass
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) = (R c).point '' intrinsicInterior (R c).model)
    (side : Fin k → Finset (Fin (T.cut o).components))
    (hside : ∀ i, (T.cut o).IsSide i (side i)) (hgen : ∀ i, (T.cut o).SideGenus (side i) 0)
    (root : Fin (T.cut o).components) (hrootpos : 0 < (T.cut o).genus root)
    (b tau : ℝ) (hb₀ : 0 ≤ b) (hb : ∀ i, H.length (κ i) < b)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (hiso : ∀ i ∈ retainedSourceEdges A T AC o X κ l p side
      (actualTrimmedAmbient l.group F b) b tau, side i = {PlanarCut.childEnd (T.cut o) side i})
    (hparent : ∀ i ∈ retainedSourceEdges A T AC o X κ l p side
      (actualTrimmedAmbient l.group F b) b tau, PlanarCut.parentEnd (T.cut o) side i = root) :
    let L := actualOriginalRetainedHarmonicTrialMap A T AC Cuts o X κ hκ l p hp hY side b tau hb
    let m₀ := nativeRetainedRootMass A T AC o X κ l p side b tau
    let m := nativeRetainedLeafMass A T AC o X κ l p side b tau
    let kap := nativeRetainedConductance A T AC o X κ l p side b tau
    Function.Injective L ∧
      ((L (fun _ => 1) : OrbitSurface l.group → ℂ) =ᵐ[OrbitSurface.area l.group] fun _ => 1) ∧
      ∀ a,
      let values := retainedFactoryCopy A T AC Cuts o X κ hκ l p hp hY side b tau a
      let u := actualGlobalStarTrial l.group F HS HD
        (fun c => physicalTrimmingRadius (Classes.length l.group c) b)
        values
      ((L a : OrbitSurface l.group → ℂ) =ᵐ[OrbitSurface.area l.group] u) ∧
      weakEnergy l.group u = ENNReal.ofReal (complexStarEnergy kap a) ∧
      complexStarMass m₀ m a ≤ ‖L a‖ ^ 2 ∧
      ∀ v x, x ∈ GlobalFactory.componentImage l.group F v ∩ actualTrimmedAmbient l.group F b → u x = values v := by
  intro L m₀ m kap
  classical
  let hf := source_lift_finite_area (B).surface hc l
  let _ := GlobalFactory.finite_components l.group F hf HS HD
  let _ := Fintype.ofFinite (GlobalFactory.Components l.group F)
  have hF := original_retained_trial_physical_lengths_lt A T AC X κ l b hb
  let copy := retainedFactoryCopy A T AC Cuts o X κ hκ l p hp hY side b tau
  obtain ⟨e⟩ := same_caller_native_completions A T AC Cuts o X κ hκ l p hp hY
  obtain ⟨hint,hinj,hroot⟩ := retained_root_leaf_copy_geometry A T AC o X κ l p side hside hgen
    root hrootpos b tau hiso
  obtain ⟨hcopy,hcopyMassEnergy⟩ := retainedFactoryCopy_mass_energy A T AC Cuts o X κ hκ l p hp hY e
    side hside root b tau hF hiso hparent hint hinj hroot
  let r := fun c : F => physicalTrimmingRadius (Classes.length l.group c) b
  let hr (c : F) : 0 < r c := physicalTrimmingRadius_pos _ b (Classes.length_pos l.group c.val)
    (hF c.val c.property)
  refine ⟨(actual_physical_graph_trial_injective l.group F HS HD hf b hb₀ hF hsmall).comp hcopy,?_,?_⟩
  · have hconst := (actualGlobalStarTrial_memLp l.group F HS HD hf r hr (copy (fun _ => 1))).coeFn_toLp
    change (L (fun _ => 1) : OrbitSurface l.group → ℂ) =ᵐ[OrbitSurface.area l.group] _ at hconst
    rw [show copy (fun _ => 1) = fun _ => 1 from
      retainedFactoryCopy_one A T AC Cuts o X κ hκ l p hp hY side b tau,
      actualGlobalStarTrial_constant l.group F HS HD r 1] at hconst
    exact hconst
  · intro a values u
    have hLp := actualGlobalStarTrial_memLp l.group F HS HD hf r hr (copy a)
    have hA : L a = hLp.toLp u := rfl
    have bounds := hcopyMassEnergy a
    refine ⟨?_,?_,?_,?_⟩
    · rw [hA]
      exact hLp.coeFn_toLp
    · have hEnergy := actual_physical_graph_trial_weak_energy_eq l.group F HS HD hf b hF hsmall (copy a)
      change weakEnergy l.group u = _ at hEnergy
      rw [hEnergy,← ENNReal.ofReal_sum_of_nonneg]
      · change ENNReal.ofReal _ = ENNReal.ofReal (complexStarEnergy kap a)
        exact congrArg ENNReal.ofReal bounds.2
      · intro c _
        have hp : 0 < Classes.length l.group c.val := Classes.length_pos l.group c.val
        exact mul_nonneg
          (div_pos hp (fullResistance_pos _ (hr c))).le (sq_nonneg _)
    · have hm := actual_physical_graph_trial_norm_lower l.group F HS HD hf b hF (copy a)
      change _ ≤ ‖L a‖^2 at hm
      exact bounds.1.ge.trans hm
    · exact actualGlobalStarTrial_trimmed_core_value l.group F HS HD b hF (copy a)

/-- Lower count in (M.3) for the deterministic original cut, below the
essential spectrum. The original cut, trial, and count use the same
physical quotient and the same retained star. -/
theorem actual_retained_star_count_le_of_essential_subquarter
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) = (R c).point '' intrinsicInterior (R c).model)
    (side : Fin k → Finset (Fin (T.cut o).components))
    (hside : ∀ i, (T.cut o).IsSide i (side i)) (hgen : ∀ i, (T.cut o).SideGenus (side i) 0)
    (root : Fin (T.cut o).components) (hrootpos : 0 < (T.cut o).genus root)
    (b tau : ℝ) (hb₀ : 0 ≤ b) (hb : ∀ i, H.length (κ i) < b)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (hiso : ∀ i ∈ retainedSourceEdges A T AC o X κ l p side
      (actualTrimmedAmbient l.group F b) b tau, side i = {PlanarCut.childEnd (T.cut o) side i})
    (hparent : ∀ i ∈ retainedSourceEdges A T AC o X κ l p side
      (actualTrimmedAmbient l.group F b) b tau, PlanarCut.parentEnd (T.cut o) side i = root)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (hess : PartialSpectral.essentialRealSpectrum (ActualOperator.laplacian l.group hG) ∩
      Iio (1 / 4 : ℝ) = ∅)
    (t : ℝ) (ht : 0 < t) (ht4 : t < 1 / 4) :
    let m₀ := nativeRetainedRootMass A T AC o X κ l p side b tau
    let m := nativeRetainedLeafMass A T AC o X κ l p side b tau
    let kap := nativeRetainedConductance A T AC o X κ l p side b tau
    (starPositiveCount m₀ m kap t : ℝ≥0∞) ≤ ActualOperator.lowEnergyMeasure l.group hG {e | e.val ≤ t} := by
  classical
  let hf:=source_lift_finite_area (B).surface hc l
  let : IsFiniteMeasure (ActualPDE.surfaceArea l.group):=⟨lt_top_iff_ne_top.mpr hf⟩
  let := GlobalFactory.finite_components l.group F hf HS HD
  let := Fintype.ofFinite (GlobalFactory.Components l.group F)
  let E:=retainedSourceEdges A T AC o X κ l p side (actualTrimmedAmbient l.group F b) b tau
  let L:=retainedFactoryCopy A T AC Cuts o X κ hκ l p hp hY side b tau
  let m0:=nativeRetainedRootMass A T AC o X κ l p side b tau
  let m:=nativeRetainedLeafMass A T AC o X κ l p side b tau
  let kap:=nativeRetainedConductance A T AC o X κ l p side b tau
  dsimp only
  have hF := original_retained_trial_physical_lengths_lt A T AC X κ l b hb
  obtain ⟨e⟩ := same_caller_native_completions A T AC Cuts o X κ hκ l p hp hY
  obtain ⟨hint,hinj,hroot⟩ := retained_root_leaf_copy_geometry A T AC o X κ l p side hside hgen
    root hrootpos b tau hiso
  have hcopy:=retainedFactoryCopy_mass_energy A T AC Cuts o X κ hκ l p hp hY e side hside
    root b tau hF hiso hparent hint hinj hroot
  have hm0 : 0 < m0:=actual_retained_root_mass_pos A T AC Cuts o X κ hκ l p hp hY side hside hgen
    root hrootpos b tau hb₀ hb hsmall hiso
  have hpos:=actual_selected_masses_conductances_pos A T AC o X κ l p side b tau hb
  obtain ⟨V,hfinite,hconst,hdim,hRayleigh⟩:=complex_star_positive_subspace_with_constant
    m0 m kap hm0 hpos.1 hpos.2 t ht.le
  let : FiniteDimensional ℂ V:=hfinite
  let J:=L.comp V.subtype
  let W:=LinearMap.range J
  have hJ : Function.Injective J:=by
    intro x y hxy
    exact Subtype.ext (hcopy.1 hxy)
  have hdimW : Module.finrank ℂ W=starPositiveCount m0 m kap t+1:=
    (LinearMap.finrank_range_of_inj hJ).trans hdim
  have hconstW : (fun _=>(1 : ℂ))∈W:=by
    refine ⟨⟨fun _=>1,hconst⟩,?_⟩
    exact retainedFactoryCopy_one A T AC Cuts o X κ hκ l p hp hY side b tau
  have hW : ∀a∈W,
      (∑c : F,conductance (Classes.length l.group c.val)
        (physicalTrimmingRadius (Classes.length l.group c.val) b)*
        ‖a (((MarkedCut.globalSideEquiv l.group F HS HD).symm (c,false)).1)-
          a (((MarkedCut.globalSideEquiv l.group F HS HD).symm (c,true)).1)‖^2)≤
        t*∑v : GlobalFactory.Components l.group F,
          (OrbitSurface.area l.group (GlobalFactory.componentImage l.group F v∩actualTrimmedAmbient l.group F b)).toReal*‖a v‖^2:=by
    rintro a ⟨v,rfl⟩
    have hh:=hcopy.2 (v : Option (Fin E.card)→ℂ)
    change _≤t*_ at ⊢
    rw [show J v=L (v : Option (Fin E.card)→ℂ) from rfl,hh.1,hh.2]
    exact hRayleigh v v.property
  have hcount := actual_physical_graph_point_count l.group F HS HD hG
    (ActualOperator.laplacian_selfAdjoint l.group hG) (ActualOperator.laplacian_nonnegative l.group hG)
    (1 / 4) (by norm_num) hess hf b hb₀ hF hsmall W hconstW t ht ht4 hW
  rw [hdimW,Nat.add_sub_cancel] at hcount
  rw [PointPrefix.actual_lowEnergy_prefix_eq_point l.group hG t ht4]
  exact hcount

end WP.V5.Stage1.RetainedGraphTrial
