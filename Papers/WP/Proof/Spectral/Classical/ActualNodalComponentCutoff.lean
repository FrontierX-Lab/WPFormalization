import Papers.WP.Proof.Spectral.ActualQuotientPDE

/-! Smooth cutoff tests supported compactly inside a single positive nodal component. -/

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped UpperHalfPlane MatrixGroups ContDiff

namespace WP.V5.Spectral.Classical

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

attribute [local instance] Classical.propDecidable

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem closure_connectedComponentIn_inter_subset
    {X : Type*} [TopologicalSpace X] {U : Set X} {x : X} (hx : x ∈ U) :
    closure (connectedComponentIn U x) ∩ U ⊆ connectedComponentIn U x := by
  rw [connectedComponentIn_eq_image hx]
  intro p hp
  let q : U := ⟨p, hp.2⟩
  have hq : q ∈ closure (connectedComponent (⟨x, hx⟩ : U)) := by
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    exact hp.1
  have hClosed : IsClosed (connectedComponent (⟨x, hx⟩ : U)) := isClosed_connectedComponent
  exact ⟨q, hClosed.closure_eq ▸ hq, rfl⟩

/-- A positive scalar cutoff localizes smoothly to an open region when
every boundary point has nonpositive section value. -/
theorem actual_open_region_positive_compact_cutoff
    (u χ : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (hχ : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ χ) UpperHalfPlane.upperHalfPlaneSet)
    (hχK : HasCompactSupport χ) (D : Set (ActualPDE.Surface Γ)) (hDOpen : IsOpen D)
    (hCl : closure D ∩ {p : ActualPDE.Surface Γ | 0 < (u p).re} ⊆ D)
    (ε : ℝ) (hε : 0 < ε) (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F)
    (hF₀ : ∀ z : ℂ, z.re ≤ ε → F z = 0) :
    let w : ActualPDE.Surface Γ → ℂ := fun p => if p ∈ D then χ p * F (u p) else 0
    ActualPDE.IsSmoothSquareIntegrable Γ w ∧ HasCompactSupport w ∧ tsupport w ⊆ D := by
  dsimp only
  let w : ActualPDE.Surface Γ → ℂ := fun p => if p ∈ D then χ p * F (u p) else 0
  change ActualPDE.IsSmoothSquareIntegrable Γ w ∧ HasCompactSupport w ∧ tsupport w ⊆ D
  have hCont : Continuous u := (OrbitSurface.continuous_iff Γ u).mpr
    ((hu.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
      (fun z : ℍ => z.im_pos)).congr (fun z => dite_eq_left z.im_pos))
  have hRe : Continuous (fun p => (u p).re) := Complex.continuous_re.comp hCont
  have hSup : support w ⊆ tsupport χ ∩ D ∩ {p | ε ≤ (u p).re} := by
    intro p hp
    have hpD : p ∈ D := by
      by_contra h
      exact hp (ite_eq_right h)
    have hprod : χ p * F (u p) ≠ 0 := by
      rwa [mem_support, show w p = χ p * F (u p) from ite_eq_left hpD] at hp
    refine ⟨⟨subset_tsupport _ (fun h => hprod (by rw [h,zero_mul])), hpD⟩, ?_⟩
    change ε ≤ (u p).re
    by_contra! h
    exact hprod (by rw [hF₀ _ h.le, mul_zero])
  let K := tsupport χ ∩ closure D ∩ {p | ε ≤ (u p).re}
  have hK : IsCompact K :=
    (hχK.inter_right isClosed_closure).inter_right (isClosed_le continuous_const hRe)
  have hKD : K ⊆ D := fun _ hp => hCl ⟨hp.1.2, hε.trans_le hp.2⟩
  have hTs : tsupport w ⊆ K := closure_minimal
    (fun p hp => ⟨⟨(hSup hp).1.1,subset_closure (hSup hp).1.2⟩,(hSup hp).2⟩) hK.isClosed
  have hwK : HasCompactSupport w := hK.of_isClosed_subset (isClosed_tsupport _) hTs
  have hLoc (z : ℍ) (hz : OrbitSurface.projection Γ z ∈ D) :
      ActualPDE.zeroExtendedLift Γ w =ᶠ[𝓝 (z : ℂ)]
        fun y => ActualPDE.zeroExtendedLift Γ χ y * F (ActualPDE.zeroExtendedLift Γ u y) := by
    let W := OrbitSurface.projection Γ ⁻¹' D
    have hW : IsOpen W := hDOpen.preimage (OrbitSurface.continuous_projection Γ)
    have hO := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hW
    filter_upwards [hO.mem_nhds (mem_image_of_mem UpperHalfPlane.coe hz)] with p hp
    obtain ⟨y, hy, rfl⟩ := hp
    have hyD : OrbitSurface.projection Γ y ∈ D := hy
    simp [ActualPDE.zeroExtendedLift, y.im_pos, w, hyD]
  have hZero (z : ℍ) (hz : OrbitSurface.projection Γ z ∉ K) :
      ActualPDE.zeroExtendedLift Γ w =ᶠ[𝓝 (z : ℂ)] 0 := by
    let W := OrbitSurface.projection Γ ⁻¹' Kᶜ
    have hW : IsOpen W := hK.isClosed.isOpen_compl.preimage (OrbitSurface.continuous_projection Γ)
    have hO := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hW
    filter_upwards [hO.mem_nhds (mem_image_of_mem UpperHalfPlane.coe hz)] with p hp
    obtain ⟨y, hy, rfl⟩ := hp
    rw [show ActualPDE.zeroExtendedLift Γ w (y : ℂ) = w (OrbitSurface.projection Γ y) from
      dite_eq_left y.im_pos]
    change w (OrbitSurface.projection Γ y) = 0
    exact image_eq_zero_of_notMem_tsupport (fun h => hy (hTs h))
  have hwDiff : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ w)
      UpperHalfPlane.upperHalfPlaneSet := by
    intro p hp
    let z : ℍ := ⟨p,hp⟩
    have hHP := UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hp
    by_cases hz : OrbitSurface.projection Γ z ∈ D
    · have hProd : ContDiffAt ℝ ∞
          (fun y => ActualPDE.zeroExtendedLift Γ χ y * F (ActualPDE.zeroExtendedLift Γ u y)) p :=
        (hχ.contDiffAt hHP).mul (hF.contDiffAt.comp p (hu.contDiffAt hHP))
      exact (hProd.congr_of_eventuallyEq (hLoc z hz)).contDiffWithinAt
    · exact ((contDiffAt_const : ContDiffAt ℝ ∞ (0 : ℂ → ℂ) p).congr_of_eventuallyEq
        (hZero z (fun h => hz (hKD h)))).contDiffWithinAt
  have hwCont : Continuous w := (OrbitSurface.continuous_iff Γ w).mpr
    ((hwDiff.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
      (fun z : ℍ => z.im_pos)).congr (fun z => dite_eq_left z.im_pos))
  exact ⟨⟨hwDiff, hwCont.memLp_of_hasCompactSupport hwK⟩, hwK, hTs.trans hKD⟩

/-- A smooth scalar truncation that vanishes at small positive values can be
localized to just one connected component. The resulting test is compactly
supported inside that component and agrees locally with the unlocalized
smooth product there. -/
theorem actual_positive_component_compact_cutoff
    (u χ : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (hχ : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ χ) UpperHalfPlane.upperHalfPlaneSet)
    (hχK : HasCompactSupport χ) (x : ActualPDE.Surface Γ) (hx : 0 < (u x).re)
    (ε : ℝ) (hε : 0 < ε) (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F)
    (hF₀ : ∀ z : ℂ, z.re ≤ ε → F z = 0) :
    let D := connectedComponentIn {p : ActualPDE.Surface Γ | 0 < (u p).re} x
    let w : ActualPDE.Surface Γ → ℂ := fun p => if p ∈ D then χ p * F (u p) else 0
    ActualPDE.IsSmoothSquareIntegrable Γ w ∧ HasCompactSupport w ∧ tsupport w ⊆ D := by
  intro D
  let U : Set (ActualPDE.Surface Γ) := {p | 0 < (u p).re}
  have hCont : Continuous u := (OrbitSurface.continuous_iff Γ u).mpr
    ((hu.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
      (fun z : ℍ => z.im_pos)).congr (fun z => dite_eq_left z.im_pos))
  have hUOpen : IsOpen U := isOpen_lt continuous_const (Complex.continuous_re.comp hCont)
  let : LocallyPathConnectedSpace (OrbitSurface Γ) :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  exact actual_open_region_positive_compact_cutoff Γ u χ hu hχ hχK D hUOpen.connectedComponentIn
    (closure_connectedComponentIn_inter_subset hx) ε hε F hF hF₀

end WP.V5.Spectral.Classical
