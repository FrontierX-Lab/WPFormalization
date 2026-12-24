import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspNativeRegionGeometry
import Papers.WP.Proof.Critical.TrueCutRecording.Window
import Papers.WP.Proof.Geometry.ActualNativeTwoCutSideGenus
import Papers.WP.Proof.Topology.ActualFiniteCutSameImageCusps

/-! A native Appendix R competitor has the correctly labeled marked cut
and the exact physical penalty in the genuinely cut source shape. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.DenseCuspZero

open WP.External WP.External.HyperbolicPacking WP.Critical
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift WP.V5.Stage1.PrimitiveTransport
open WP.V5.Stage1.TrueCutRecording

/-- Read the genuine component labels and Gauss--Bonnet area of a fixed
native competitor. The centre here is the chosen component of that region. -/
theorem NativePenaltyRegion.marked_readout (Δ : Subgroup SL(2, ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (R : NativePenaltyRegion Δ) (hf : OrbitSurface.area Δ univ ≠ ⊤)
    {n : ℕ} (labels : Fin n ≃ ParabolicCuspClass Δ) :
    let D := MarkedCut.cutData Δ R.waist R.injective R.simple R.disjoint hf labels
    let c := MarkedCut.componentEquiv Δ R.waist R.injective R.simple R.disjoint hf labels R.centre
    (∀ i, ∃! b : Fin 2, D.edgeVertex (i,b) = c) ∧
    R.cusps = CutGraphData.cuspCount D c ∧
    (OrbitSurface.area Δ R.region).toReal =
      2 * Real.pi * (2 * (D.genus c : ℝ) + (D.boundaryCount c : ℝ) - 2) := by
  classical
  let F := orderedCut Δ R.waist
  let z := GlobalFactory.lift Δ F R.centre
  let K := componentImage Δ F R.centre
  let e := MarkedCut.componentEquiv Δ R.waist R.injective R.simple R.disjoint hf labels
  let c := e R.centre
  have hGeometry := NativePenaltyRegion.interior_frontier Δ R
  have hNull : OrbitSurface.area Δ (frontier R.region) = 0 := by
    rw [hGeometry.2]
    exact cutTrace_area_zero Δ F
  have hAreaClosed : OrbitSurface.area Δ R.region = OrbitSurface.area Δ K := by
    apply measure_congr
    filter_upwards [(measure_eq_zero_iff_ae_notMem).mp hNull] with x hx
    change (x ∈ R.region) = (x ∈ componentImage Δ F R.centre)
    rw [← hGeometry.1]
    exact propext ⟨fun h => by
      by_contra h'
      exact hx ⟨subset_closure h, h'⟩, fun h => interior_subset h⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    obtain ⟨b, hb, hUnique⟩ := R.connectedSide i
    exact ⟨b, congrArg e hb, fun b' hb' => hUnique b' (e.injective hb')⟩
  · have hCusp := cusp_fiber_card_eq_of_sameImage Δ R.waist R.injective R.simple R.disjoint
      hf labels R.centre F z (GlobalFactory.lift_mem Δ F R.centre)
      (orderedCut_simple Δ R.waist R.simple) (orderedCut_disjoint Δ R.waist R.disjoint) rfl
    change R.cusps = Fintype.card {j : Fin n //
        (MarkedCut.cutData Δ R.waist R.injective R.simple R.disjoint hf labels).cuspVertex j = c}
    rw [← Nat.card_eq_fintype_card]
    exact hCusp.symm
  · rw [hAreaClosed]
    simpa only [K, F, e, c, Equiv.symm_apply_apply, Measure.real_def] using
      native_cut_component_area_real Δ R.waist R.injective R.simple R.disjoint hf labels c

universe u v
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance nativePenaltyShapeDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance nativePenaltyShapeFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l

/-- Every actual native competitor determines an actual individually
bounded original tuple and its marked centre. The exact formula uses the
same actual original cusp classes and area. -/
theorem actual_native_penalty_region_shape {n : ℕ} (labels : Fin n ≃ ParabolicCuspClass l.group)
    (R : NativePenaltyRegion l.group) (W β : ℝ)
    (hW : ∀ i, Classes.length l.group (R.waist i) ≤ W) :
    ∃ σ : Window B R.rank W,
      let D := descriptor B hc l labels σ
      ∃ c : Fin D.components,
        (∀ i, nativeTuple B hc l σ i = R.waist i) ∧
        (∀ i, ∃! b : Fin 2, D.edgeVertex (i,b) = c) ∧
        R.cusps = CutGraphData.cuspCount D c ∧
        (OrbitSurface.area l.group R.region).toReal =
          2 * Real.pi * (2 * (D.genus c : ℝ) + (D.boundaryCount c : ℝ) - 2) ∧
        R.ratio β = ((∑ i, B.curves.length (σ.val i)) + β * CutGraphData.cuspCount D c) /
          (2 * Real.pi * (2 * (D.genus c : ℝ) + (D.boundaryCount c : ℝ) - 2)) := by
  classical
  let P := primitiveEquiv B.surface hc B.curves l
  let κ (i : Fin R.rank) := P.symm (R.waist i)
  have hκ (i : Fin R.rank) : P (κ i) = R.waist i := P.apply_symm_apply _
  have hLength (i : Fin R.rank) : B.curves.length (κ i) = Classes.length l.group (R.waist i) := by
    rw [← primitiveEquiv_length B.surface hc B.curves l, hκ i]
  let σ : Window B R.rank W := ⟨κ, P.symm.injective.comp R.injective,
    fun i => by
      apply (primitiveEquiv_simpleTrace_iff B hc l (κ i)).mpr
      change InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (P (κ i))).axis)
        (Ico 0 (Classes.length l.group (P (κ i))))
      rw [hκ i]
      exact R.simple i,
    fun i j hij => by
      apply (primitiveEquiv_disjoint_iff B.surface hc B.curves l (κ i) (κ j)).mp
      change Disjoint (Classes.trace l.group (P (κ i))) (Classes.trace l.group (P (κ j)))
      rw [hκ i, hκ j]
      exact R.disjoint i j hij,
    fun i => (hLength i).trans_le (hW i)⟩
  let hf := source_lift_finite_area B.surface hc l
  have hRead (f : Fin R.rank → Classes.Primitive l.group)
      (hi : Function.Injective f) (hs : ∀ i,
        InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (f i)).axis)
          (Ico 0 (Classes.length l.group (f i))))
      (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (f i)) (Classes.trace l.group (f j)))
      (hF : f = R.waist) :
      let D := OriginalMarkedCut.cutData B hc l f hi hs hd labels
      ∃ c : Fin D.components,
        (∀ i, ∃! b : Fin 2, D.edgeVertex (i,b) = c) ∧
        R.cusps = CutGraphData.cuspCount D c ∧
        (OrbitSurface.area l.group R.region).toReal =
          2 * Real.pi * (2 * (D.genus c : ℝ) + (D.boundaryCount c : ℝ) - 2) := by
    subst f
    exact ⟨_, NativePenaltyRegion.marked_readout l.group R hf labels⟩
  obtain ⟨c, hSides, hCusp, hArea⟩ := hRead (nativeTuple B hc l σ)
    (nativeTuple_injective B hc l σ) (nativeTuple_simple B hc l σ) (nativeTuple_disjoint B hc l σ)
    (funext hκ)
  refine ⟨σ, c, hκ, hSides, hCusp, hArea, ?_⟩
  have hs : 0 ≤ ∑ i, Classes.length l.group (R.waist i) :=
    Finset.sum_nonneg fun i _ => (Classes.length_pos l.group (R.waist i)).le
  unfold NativePenaltyRegion.ratio
  rw [NativePenaltyRegion.perimeter_eq l.group R, ENNReal.toReal_ofReal hs, hCusp, hArea]
  simp only [descriptor, show ∀ i, B.curves.length (σ.val i) = Classes.length l.group (R.waist i) from hLength]

end WP.V5.Stage1.DenseCuspZero
