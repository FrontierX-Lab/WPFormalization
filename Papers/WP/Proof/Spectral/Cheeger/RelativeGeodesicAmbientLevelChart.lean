import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualAmbientLevelFlow
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualLevelLocalConnected

/-! Charts of the ambient first integral at original interior and physical boundary points. -/

noncomputable section
set_option autoImplicit false
open Set Filter Metric Topology
open scoped ContDiff UpperHalfPlane MatrixGroups Manifold

namespace WP.Spectral.RelativeGeodesic

open WP.Geometry.HyperbolicModel Axial ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Task2.CriticalMoving

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A regular ambient scalar chart seen in an actual lifted Klein sheet. -/
structure AmbientLevelKleinChart (C : Set ℍ) (F : OrbitSurface Γ → ℝ)
    (z : ℍ) (r : ℝ) where
  neighborhood : Set ℍ
  isOpen : IsOpen neighborhood
  center_mem : z ∈ neighborhood
  coords : OpenPartialHomeomorph ℂ (ℝ × ℝ)
  source_mem : klein z ∈ coords.source
  first_value : ∀ w : ℍ, (coords (klein w)).1 = F (OrbitSurface.projection Γ w)
  second_set : Set ℝ
  second_ordConnected : OrdConnected second_set
  side_iff : ∀ w ∈ neighborhood, w ∈ C ↔ (coords (klein w)).2 ∈ second_set
  interior_or_boundary :
    (z ∈ interior C ∧ second_set = univ) ∨
      (z ∈ frontier C ∧ second_set = Iic 0 ∧ coords (klein z) = (r, 0))
  smooth_forward : ContDiffAt ℝ ∞ coords (klein z)
  smooth_inverse : ContDiffAt ℝ ∞ coords.symm (coords (klein z))

/-- An ambient scalar agreeing on the cut near the level admits the same
physical interval and half-interval charts as the original regular lift. -/
theorem exists_ambientLevelKleinChart
    (C : Set ℍ) (hc : IsClosed C) (hConv : GeodesicallyConvex C)
    (o : ℍ) (ho : o ∈ interior C) (hGeo : LocallyGeodesicBoundary C)
    (u : Space Γ C → ℝ) (φ : ℂ → ℝ) (r : ℝ) (hReg : RegularRelativeLevel C φ r)
    (hRead : ∀ w : C, φ (w.val : ℂ) = u (restrictedProjection Γ C w))
    (F : OrbitSurface Γ → ℝ) (W : Set (OrbitSurface Γ))
    (hF : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ F) (hW : IsOpen W)
    (hFW : ∀ x : Space Γ C, x.val ∈ W → F x = u x)
    (z : ℍ) (hz : z ∈ C) (hzW : OrbitSurface.projection Γ z ∈ W)
    (hzφ : φ (z : ℂ) = r)
    (hD : fderiv ℝ (F ∘ originalComplexOrbitProjection Γ) (z : ℂ) =
      fderiv ℝ φ (z : ℂ)) :
    Nonempty (AmbientLevelKleinChart Γ C F z r) := by
  let f := F ∘ originalComplexOrbitProjection Γ
  have hf : ContDiffOn ℝ ∞ f ActualPDE.upperHalfPlaneSet := fun w hw =>
    ((hF _).comp _ (originalComplexOrbitProjection_contMDiffAt Γ w hw)).contDiffAt.contDiffWithinAt
  have hAgree (w : ℍ) (hw : w ∈ C) (hwW : OrbitSurface.projection Γ w ∈ W) :
      f (w : ℂ) = φ (w : ℂ) := by
    change F (originalComplexOrbitProjection Γ (w : ℂ)) = φ (w : ℂ)
    rw [originalComplexOrbitProjection_apply]
    exact (hFW (restrictedProjection Γ C ⟨w, hw⟩) hwW).trans (hRead ⟨w, hw⟩).symm
  have hzr : f (z : ℂ) = r := (hAgree z hz hzW).trans hzφ
  by_cases hzI : z ∈ interior C
  · have hD' : fderiv ℝ f (z : ℂ) ≠ 0 := hD.symm ▸ hReg.1 z hz hzφ
    obtain ⟨hs, hNZ⟩ := regular_klein_coordinate f z hf hD'
    obtain ⟨g, e, he, hCoord, hInv⟩ :=
      exists_smooth_interior_level_chart (f ∘ inverseKlein) (klein z) hs hNZ
    refine ⟨⟨interior C, isOpen_interior, hzI, e, he, ?_, univ, inferInstance,
      ?_, Or.inl ⟨hzI, rfl⟩, ?_, hInv⟩⟩
    · intro w
      rw [hCoord]
      change f (inverseKlein (klein w)) = _
      rw [inverseKlein_klein]
      exact originalComplexOrbitProjection_apply Γ w ▸ rfl
    · intro w hw
      exact iff_of_true (interior_subset hw) trivial
    · exact (hs.prodMk g.contDiff.contDiffAt).congr_of_eventuallyEq (Eventually.of_forall hCoord)
  · have hzB : z ∈ frontier C := by
      rw [frontier, hc.closure_eq]
      exact ⟨hz, hzI⟩
    obtain ⟨A, U, hU, hzU, hEq, hφD⟩ := hReg.2 z hzB hzφ
    have hAxis : ∀ t : ℝ, conjugateAxis A t = z →
        deriv (fun s : ℝ => f (conjugateAxis A s : ℍ)) t ≠ 0 := by
      intro t ht
      have hCont : Continuous (conjugateAxis A) := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
        (WP.V5.Stage1.JointCarrierFlux.contDiff_conjugateAxis_coe A).continuous
      have hLocal : U ∩ (OrbitSurface.projection Γ ⁻¹' W) ∈ 𝓝 (conjugateAxis A t) := by
        rw [ht]
        exact (hU.inter (hW.preimage (OrbitSurface.continuous_projection Γ))).mem_nhds ⟨hzU, hzW⟩
      have hSame : (fun s : ℝ => f (conjugateAxis A s : ℍ)) =ᶠ[𝓝 t]
          fun s : ℝ => φ (conjugateAxis A s : ℍ) := by
        filter_upwards [hCont.continuousAt hLocal] with s hs
        have hsB : conjugateAxis A s ∈ frontier C :=
          (hEq.symm.subset ⟨hs.1, mem_range_self s⟩).2
        exact hAgree _ (hc.frontier_subset hsB) hs.2
      rw [hSame.deriv_eq]
      exact hφD t ht
    obtain ⟨ρ, e, hρ, he, hCenter, hFirst, hSide, _, hSmooth, hInv⟩ :=
      exists_actual_regular_level_boundary_chart_at C o z hc hConv ho hGeo hzB f r hzr hf
        ⟨A, U, hU, hzU, hEq, hAxis⟩
    let N := klein ⁻¹' ball (klein z) ρ
    refine ⟨⟨N, isOpen_ball.preimage continuous_klein, mem_ball_self hρ, e, he, ?_, Iic 0,
      inferInstance, ?_, Or.inr ⟨hzB, rfl, hCenter⟩, hSmooth, hInv⟩⟩
    · intro w
      rw [hFirst, inverseKlein_klein]
      change F (originalComplexOrbitProjection Γ (w : ℂ)) = _
      rw [originalComplexOrbitProjection_apply]
    · intro w hw
      have hh := hSide _ hw
      constructor
      · intro hy
        exact hh.mp (mem_image_of_mem _ hy)
      · intro hy
        obtain ⟨w', hw', heq⟩ := hh.mpr hy
        exact klein_injective heq ▸ hw'

end WP.Spectral.RelativeGeodesic
