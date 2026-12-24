import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualReferenceEndOperators
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualGreenEndCutoffLift

/-! The cyclic multiplier is the original descended cutoff on the
embedded open end, and its literal zero extension on the model. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology UpperHalfPlane MatrixGroups ContDiff

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

variable (H G : Subgroup SL(2, ℝ)) (hHG : H ≤ G)

def actualCyclicCutoff (V : Set ℍ) (χ : OrbitSurface G → ℝ) : OrbitSurface H → ℝ :=
  (OrbitSurface.projection H '' V).indicator (χ ∘ SubgroupLoops.inclusion H G hHG)

/-- The model cutoff has exactly the original physical value on the end. -/
theorem actual_cyclic_cutoff_projection (V : Set ℍ) (χ : OrbitSurface G → ℝ) (z : ℍ) (hz : z ∈ V) :
    actualCyclicCutoff H G hHG V χ (OrbitSurface.projection H z) =
      χ (OrbitSurface.projection G z) := by
  rw [actualCyclicCutoff,indicator_of_mem (mem_image_of_mem _ hz),Function.comp_apply,
    SubgroupLoops.inclusion_projection]

private theorem real_cast_tsupport {X : Type*} [TopologicalSpace X] (u : X → ℝ) :
    tsupport (fun x => (u x : ℂ)) = tsupport u := by
  unfold tsupport
  congr 1
  ext x
  simp only [Function.mem_support,ne_eq,Complex.ofReal_eq_zero]

/-- A closed physical support inside the model end makes the model
cutoff smooth, supported in that end, and paired with the original
cutoff on the original surface. -/
theorem actual_cyclic_cutoff_smooth_supported
    (V : Set ℍ) (hV : IsOpen V) (K : Set (OrbitSurface H)) (hK : IsClosed K)
    (hKV : K ⊆ OrbitSurface.projection H '' V)
    (χ : OrbitSurface G → ℝ)
    (hχ : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift G (fun q => (χ q : ℂ)))
      ActualPDE.upperHalfPlaneSet)
    (hZero : ∀ q ∈ OrbitSurface.projection H '' V, q ∉ K →
      χ (SubgroupLoops.inclusion H G hHG q) = 0) :
    let f := actualCyclicCutoff H G hHG V χ
    ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift H (fun q => (f q : ℂ)))
      ActualPDE.upperHalfPlaneSet ∧ tsupport f ⊆ K ∧
      tsupport f ⊆ SubgroupLoops.inclusion H G hHG ⁻¹' tsupport χ := by
  intro f
  have hOff (q : OrbitSurface H) (hq : q ∉ K) : f q = 0 := by
    by_cases hB : q ∈ OrbitSurface.projection H '' V
    · exact (indicator_of_mem hB _).trans (hZero q hB hq)
    · exact indicator_of_notMem hB _
  have hSupport : tsupport f ⊆ K := closure_minimal (fun q hq => by
    by_contra hn
    exact hq (hOff q hn)) hK
  have hIncl : tsupport f ⊆ SubgroupLoops.inclusion H G hHG ⁻¹' tsupport χ := by
    refine closure_minimal ?_ ((isClosed_tsupport χ).preimage
      (SubgroupLoops.inclusion H G hHG).continuous)
    intro q hq
    have hqK := hSupport (subset_closure hq)
    change f q ≠ 0 at hq
    rw [show f q = χ (SubgroupLoops.inclusion H G hHG q) from indicator_of_mem (hKV hqK) _] at hq
    exact subset_tsupport χ hq
  refine ⟨?_,hSupport,hIncl⟩
  let F := ActualPDE.zeroExtendedLift H (fun q => (f q : ℂ))
  let R := ActualPDE.zeroExtendedLift G (fun q => (χ q : ℂ))
  apply UpperHalfPlane.isOpen_upperHalfPlaneSet.contDiffOn_iff.mpr
  intro z hz
  let w : ℍ := ⟨z,hz⟩
  have hzW : (w : ℂ) = z := rfl
  let B := OrbitSurface.projection H '' V
  have hB : IsOpen B := (OrbitSurface.isOpenQuotientMap_projection H).isOpenMap V hV
  by_cases h : OrbitSurface.projection H w ∈ B
  · have hEq : F =ᶠ[𝓝 z] R := by
      rw [← hzW,← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq]
      change ∀ᶠ x : ℍ in 𝓝 w, F x = R x
      have hN := (OrbitSurface.continuous_projection H).continuousAt (hB.mem_nhds h)
      filter_upwards [hN] with x hx
      have hχx : f (OrbitSurface.projection H x) = χ (OrbitSurface.projection G x) := by
        change B.indicator (χ ∘ SubgroupLoops.inclusion H G hHG) (OrbitSurface.projection H x) = _
        have hx' : OrbitSurface.projection H x ∈ B := hx
        rw [indicator_of_mem hx',Function.comp_apply,SubgroupLoops.inclusion_projection]
      have hxP : 0 < (x : ℂ).im := x.im_pos
      simp only [F,R,ActualPDE.zeroExtendedLift,dite_eq_left hxP,hχx]
    exact (hχ.contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)).congr_of_eventuallyEq hEq
  · have hwK : OrbitSurface.projection H w ∉ K := fun hk => h (hKV hk)
    have hEq : F =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
      rw [← hzW,← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq]
      change ∀ᶠ x : ℍ in 𝓝 w, F x = 0
      have hN := (OrbitSurface.continuous_projection H).continuousAt (hK.isOpen_compl.mem_nhds hwK)
      filter_upwards [hN] with x hx
      have hxP : 0 < (x : ℂ).im := x.im_pos
      simp only [F,ActualPDE.zeroExtendedLift,dite_eq_left hxP,hOff _ hx,Complex.ofReal_zero]
    exact contDiffAt_const.congr_of_eventuallyEq hEq

/-- Given the compact transition of the same cyclic radial cutoff, the
actual reference operator hypotheses are inherited from the original
surface cutoff and its actual closed embedding. -/
theorem actual_cyclic_cutoff_reference_data
    [DiscreteTopology H] [IsCancelSMul H ℍ] [DiscreteTopology G] [IsCancelSMul G ℍ]
    (V : Set ℍ) (hV : IsOpen V) (K : Set (OrbitSurface H)) (hK : IsClosed K)
    (hKV : K ⊆ OrbitSurface.projection H '' V)
    (hFibre : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection G x = OrbitSurface.projection G y →
      OrbitSurface.projection H x = OrbitSurface.projection H y)
    (χ : OrbitSurface G → ℝ)
    (hχ : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift G (fun q => (χ q : ℂ)))
      ActualPDE.upperHalfPlaneSet)
    (hBounds : ∀ q, |χ q| ≤ 1) (hSupp : tsupport χ ⊆ OrbitSurface.projection G '' V)
    (hZero : ∀ q ∈ OrbitSurface.projection H '' V, q ∉ K →
      χ (SubgroupLoops.inclusion H G hHG q) = 0)
    (hTrans : ∃ L : Set (OrbitSurface H), IsCompact L ∧ ∀ q ∉ L, ∃ a : ℝ,
      actualCyclicCutoff H G hHG V χ =ᶠ[𝓝 q] fun _ => a) :
    ActualEndReferenceCutoff H G hHG V (actualCyclicCutoff H G hHG V χ) := by
  let f := actualCyclicCutoff H G hHG V χ
  have hF := actual_cyclic_cutoff_smooth_supported H G hHG V hV K hK hKV χ hχ hZero
  have hfSupp : tsupport (fun q => (f q : ℂ)) ⊆ OrbitSurface.projection H '' V := by
    rw [real_cast_tsupport f]
    exact hF.2.1.trans hKV
  refine ⟨hF.1,?_,hfSupp,?_,hTrans⟩
  · intro q
    change |f q| ≤ 1
    by_cases hq : q ∈ OrbitSurface.projection H '' V
    · exact (congrArg abs (indicator_of_mem hq _)).trans_le (hBounds _)
    · rw [show f q = 0 from indicator_of_notMem hq _,abs_zero]
      exact zero_le_one
  · apply actual_end_cutoff_support_closedEmbedding H G hHG V hV hFibre _ (fun q => (χ q : ℂ)) hfSupp
      (by simpa only [real_cast_tsupport χ] using hSupp)
    intro z hz
    exact congrArg Complex.ofReal (actual_cyclic_cutoff_projection H G hHG V χ z hz)

/-- The whole cyclic cutoff world function is the exact literal lift
through the chosen saturated embedded end. -/
theorem actual_cyclic_cutoff_whole_projection (V : Set ℍ)
    (hSat : OrbitSurface.projection H ⁻¹' (OrbitSurface.projection H '' V) = V)
    (χ : OrbitSurface G → ℝ) :
    actualCyclicCutoff H G hHG V χ ∘ OrbitSurface.projection H = actualGreenEndCutoffLift V χ := by
  funext z
  by_cases hz : z ∈ V
  · rw [Function.comp_apply,actual_cyclic_cutoff_projection H G hHG V χ z hz,
      actualGreenEndCutoffLift,indicator_of_mem hz]
    rfl
  · have hz' : OrbitSurface.projection H z ∉ OrbitSurface.projection H '' V := by
      intro h
      exact hz (hSat ▸ (show z ∈ OrbitSurface.projection H ⁻¹'
        (OrbitSurface.projection H '' V) from h))
    rw [Function.comp_apply,actualCyclicCutoff,indicator_of_notMem hz',
      actualGreenEndCutoffLift,indicator_of_notMem hz]

/-- Closed model support follows directly from the proved original
world lift support, using the actual open quotient map. -/
theorem actual_cyclic_cutoff_support_of_world (V : Set ℍ)
    (hSat : OrbitSurface.projection H ⁻¹' (OrbitSurface.projection H '' V) = V)
    (χ : OrbitSurface G → ℝ) (hWorld : tsupport (actualGreenEndCutoffLift V χ) ⊆ V) :
    tsupport (actualCyclicCutoff H G hHG V χ) ⊆ OrbitSurface.projection H '' V := by
  let π := OrbitSurface.projection H
  let f := actualCyclicCutoff H G hHG V χ
  have hCl : π ⁻¹' tsupport f = tsupport (f ∘ π) :=
    (OrbitSurface.isOpenQuotientMap_projection H).isOpenMap.preimage_closure_eq_closure_preimage
      (OrbitSurface.continuous_projection H) _
  intro q hq
  obtain ⟨x,rfl⟩ := OrbitSurface.projection_surjective H q
  have hx : x ∈ π ⁻¹' tsupport f := hq
  rw [hCl,actual_cyclic_cutoff_whole_projection H G hHG V hSat χ] at hx
  exact ⟨x,hWorld hx,rfl⟩

/-- Every cutoff in a genuine original nested pair transfers to the
same cyclic model as a bounded smooth original graph multiplier. -/
theorem actual_cyclic_cutoff_reference_of_world
    [DiscreteTopology H] [IsCancelSMul H ℍ] [DiscreteTopology G] [IsCancelSMul G ℍ]
    (V : Set ℍ) (hV : IsOpen V)
    (hSat : OrbitSurface.projection H ⁻¹' (OrbitSurface.projection H '' V) = V)
    (hFibre : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection G x = OrbitSurface.projection G y →
      OrbitSurface.projection H x = OrbitSurface.projection H y)
    (χ : OrbitSurface G → ℝ)
    (hχ : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift G (fun q => (χ q : ℂ)))
      ActualPDE.upperHalfPlaneSet)
    (hBounds : ∀ q, |χ q| ≤ 1) (hSupp : tsupport χ ⊆ OrbitSurface.projection G '' V)
    (hWorld : tsupport (actualGreenEndCutoffLift V χ) ⊆ V)
    (hTrans : ∃ L : Set (OrbitSurface H), IsCompact L ∧ ∀ q ∉ L, ∃ a : ℝ,
      actualCyclicCutoff H G hHG V χ =ᶠ[𝓝 q] fun _ => a) :
    ActualEndReferenceCutoff H G hHG V (actualCyclicCutoff H G hHG V χ) := by
  let f := actualCyclicCutoff H G hHG V χ
  have hF : tsupport f ⊆ OrbitSurface.projection H '' V :=
    actual_cyclic_cutoff_support_of_world H G hHG V hSat χ hWorld
  refine actual_cyclic_cutoff_reference_data H G hHG V hV (tsupport f)
    (isClosed_tsupport f) hF hFibre χ hχ hBounds hSupp ?_ hTrans
  intro q hq hqF
  have h := image_eq_zero_of_notMem_tsupport hqF
  rwa [show f q = χ (SubgroupLoops.inclusion H G hHG q) from indicator_of_mem hq _] at h

end WP.V5.Spectral.SchulzeExact
