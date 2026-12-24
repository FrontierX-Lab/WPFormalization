import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualOrbitLevelDifferential
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRegularLeafScalarExtension

/-! Smooth ambient extension with the actual regular differential on the compact cut level. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff UpperHalfPlane MatrixGroups Manifold

namespace WP.Spectral.RelativeGeodesic

open WP.Geometry.HyperbolicModel ConvexDomain
open WP.V5.Task2.CriticalMoving

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A compact regular level on the actual quotient admits an ambient
smooth scalar with the same differential in every original lift there. -/
theorem exists_originalAmbientLevelExtension
    (C : Set ℍ) (hInv : Invariant Γ C) (hClosure : closure (interior C) = C)
    (u : Space Γ C → ℝ) (φ : ℂ → ℝ) (r : ℝ)
    (hφ : ContDiffOn ℝ ∞ φ ActualPDE.upperHalfPlaneSet)
    (hRead : ∀ w : C, φ (w.val : ℂ) = u (restrictedProjection Γ C w))
    (hCompact : IsCompact {x : Space Γ C | u x = r}) :
    ∃ (F : OrbitSurface Γ → ℝ) (W : Set (OrbitSurface Γ)),
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ F ∧ IsOpen W ∧
      (Subtype.val '' {x : Space Γ C | u x = r}) ⊆ W ∧
      (∀ x : Space Γ C, x.val ∈ W → F x = u x) ∧
      ∀ z : C, OrbitSurface.projection Γ z.val ∈ W →
        fderiv ℝ (F ∘ originalComplexOrbitProjection Γ) (z.val : ℂ) =
          fderiv ℝ φ (z.val : ℂ) := by
  let K := Subtype.val '' {x : Space Γ C | u x = r}
  let U (a : ℍ) := (OrbitSurface.localInverse Γ a).source
  have hK : IsCompact K := hCompact.image continuous_subtype_val
  have hU (a : ℍ) : IsOpen (U a) := (OrbitSurface.localInverse Γ a).open_source
  have hCover : K ⊆ ⋃ a, U a := by
    intro q _
    obtain ⟨a, ha⟩ := originalAmbientLevelLift_cover Γ q
    exact mem_iUnion.mpr ⟨a, ha⟩
  let : IsManifold 𝓘(ℝ, ℂ) ∞ (OrbitSurface Γ) := IsManifold.of_le (show ∞ ≤ ω from le_top)
  obtain ⟨F, W, hF, hW, hKW, hFW⟩ :=
    exists_smooth_ambient_extension_of_local_scalar_lifts 𝓘(ℝ, ℂ) K hK (imageDomain Γ C)
      u U hU hCover (originalAmbientLevelLift Γ φ) (originalAmbientLevelLift_contMDiffOn Γ φ hφ)
      (originalAmbientLevelLift_eq_on_piece Γ C hInv u φ hRead)
  refine ⟨F, W, hF, hW, hKW, hFW, ?_⟩
  intro z hz
  let P := originalComplexOrbitProjection Γ
  let O := OrbitSurface.projection Γ ⁻¹' W ∩ interior C
  let S := ((↑) : ℍ → ℂ) '' O
  have hO : IsOpen O :=
    (hW.preimage (OrbitSurface.continuous_projection Γ)).inter isOpen_interior
  have hzI : z.val ∈ closure (interior C) := hClosure.symm ▸ z.property
  have hzO : z.val ∈ closure O :=
    (hW.preimage (OrbitSurface.continuous_projection Γ)).inter_closure ⟨hz, hzI⟩
  have hS : IsOpen S := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hO
  have hzS : (z.val : ℂ) ∈ closure S :=
    mem_closure_image UpperHalfPlane.continuous_coe.continuousAt hzO
  have hOpen : IsOpen ActualPDE.upperHalfPlaneSet :=
    isOpen_lt continuous_const Complex.continuous_im
  have hφz := hφ.contDiffAt (hOpen.mem_nhds z.val.im_pos)
  have hFz : ContDiffAt ℝ ∞ (F ∘ P) (z.val : ℂ) :=
    ((hF _).comp _ (originalComplexOrbitProjection_contMDiffAt Γ _ z.val.im_pos)).contDiffAt
  apply fderiv_eq_at_closure_of_open_agreement _ _ _ S hFz hφz hS hzS
  rintro _ ⟨w, ⟨hwW, hwC⟩, rfl⟩
  have hw : w ∈ C := interior_subset hwC
  have he := hFW (restrictedProjection Γ C ⟨w, hw⟩) hwW
  change F (P (w : ℂ)) = φ (w : ℂ)
  rw [show P (w : ℂ) = OrbitSurface.projection Γ w from originalComplexOrbitProjection_apply Γ w]
  exact he.trans (hRead ⟨w, hw⟩).symm

end WP.Spectral.RelativeGeodesic
