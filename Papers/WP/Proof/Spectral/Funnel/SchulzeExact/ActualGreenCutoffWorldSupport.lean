import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualGreenEndCutoffLift
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalEndPartitionCutoff

/-! An embedded original end contains the closed world support of its
lifted observer. The actual radial readouts locate its transition there. -/

noncomputable section
set_option autoImplicit false

open Set Function Filter
open WP.Geometry.HyperbolicModel
open scoped MatrixGroups UpperHalfPlane Topology

namespace WP.V5.Spectral.SchulzeExact

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]

/-- The closure of a saturated cyclic cutout has no extra lift over
its actual open image in the surface. -/
theorem actual_end_closure_preimage_eq
    (H : Subgroup Γ) (V : Set ℍ) (hV : IsOpen V)
    (hSat : ∀ g : H, ∀ x, g • x ∈ V ↔ x ∈ V)
    (hFibre : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection Γ x = OrbitSurface.projection Γ y →
      ∃ g : H, g • x = y) :
    closure V ∩ (OrbitSurface.projection Γ ⁻¹' (OrbitSurface.projection Γ '' V)) = V := by
  ext x
  constructor
  · rintro ⟨hx,hy,hY,hQ⟩
    obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ x hy).mp hQ.symm
    let U := (fun z : ℍ => g • z) ⁻¹' V
    have hU : IsOpen U := hV.preimage
      (show Continuous (fun z : ℍ => g • z) from continuous_const_smul (g : SL(2, ℝ)))
    have hxU : x ∈ U := by change g • x ∈ V; rwa [hg]
    obtain ⟨z,hzU,hz⟩ := mem_closure_iff.mp hx U hU hxU
    have hgz : g • z ∈ V := hzU
    obtain ⟨h,hh⟩ := hFibre z hz (g • z) hgz (OrbitSurface.projection_smul Γ g z).symm
    have he : (h : Γ) = g := IsCancelSMul.right_cancel (h : Γ) g z hh
    have hgV : (h : Γ) • x ∈ V := by rwa [he,hg]
    exact (hSat h x).mp hgV
  · intro hx
    exact ⟨subset_closure hx,⟨x,hx,rfl⟩⟩

/-- A true original quotient cutoff with closed support in an embedded
end has closed support upstairs in the same chosen cutout. -/
theorem actual_green_lift_tsupport_subset
    (H : Subgroup Γ) (V : Set ℍ) (hV : IsOpen V)
    (hSat : ∀ g : H, ∀ x, g • x ∈ V ↔ x ∈ V)
    (hFibre : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection Γ x = OrbitSurface.projection Γ y →
      ∃ g : H, g • x = y)
    (J : OrbitSurface Γ → ℝ) (hJ : tsupport J ⊆ OrbitSurface.projection Γ '' V) :
    tsupport (actualGreenEndCutoffLift V J) ⊆ V := by
  let π := OrbitSurface.projection Γ
  have hClosed : IsClosed (π ⁻¹' tsupport J) :=
    isClosed_closure.preimage (OrbitSurface.continuous_projection Γ)
  have hWorld : tsupport (actualGreenEndCutoffLift V J) ⊆ closure V ∩ (π ⁻¹' tsupport J) := by
    apply closure_minimal _ (isClosed_closure.inter hClosed)
    intro x hx
    have hxV : x ∈ V := by
      by_contra h
      exact hx (indicator_of_notMem h _)
    refine ⟨subset_closure hxV,subset_tsupport J ?_⟩
    change actualGreenEndCutoffLift V J x ≠ 0 at hx
    change J (π x) ≠ 0
    simpa only [actualGreenEndCutoffLift,indicator_of_mem hxV,Function.comp_apply,π] using hx
  intro x hx
  have h := hWorld hx
  rw [← actual_end_closure_preimage_eq Γ H V hV hSat hFibre]
  exact ⟨h.1,hJ h.2⟩

/-- The world lift agrees locally with the original quotient pullback
inside the embedded end and vanishes locally outside it. -/
theorem actual_green_lift_local_readout
    (H : Subgroup Γ) (V : Set ℍ) (hV : IsOpen V)
    (hSat : ∀ g : H, ∀ x, g • x ∈ V ↔ x ∈ V)
    (hFibre : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection Γ x = OrbitSurface.projection Γ y →
      ∃ g : H, g • x = y)
    (J : OrbitSurface Γ → ℝ) (hJ : tsupport J ⊆ OrbitSurface.projection Γ '' V) :
    (∀ x ∈ V, actualGreenEndCutoffLift V J =ᶠ[𝓝 x] J ∘ OrbitSurface.projection Γ) ∧
    ∀ x ∉ V, actualGreenEndCutoffLift V J =ᶠ[𝓝 x] (0 : ℍ → ℝ) := by
  constructor
  · intro x hx
    filter_upwards [hV.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  · intro x hx
    have hSupp := actual_green_lift_tsupport_subset Γ H V hV hSat hFibre J hJ
    have hOut : x ∈ (tsupport (actualGreenEndCutoffLift V J))ᶜ := fun h => hx (hSupp h)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hOut] with y hy
    exact image_eq_zero_of_notMem_tsupport hy

private theorem actual_physical_cutoff_pos {a b r : ℝ} (hab : a < b) (hr : a < r) :
    0 < physicalEndExteriorCutoff a b r := by
  change 0 < Real.sin ((Real.pi / 2) * Real.smoothTransition ((r - a) / (b - a)))
  have h₀ : 0 < (r - a) / (b - a) := div_pos (sub_pos.mpr hr) (sub_pos.mpr hab)
  apply Real.sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) (Real.smoothTransition.pos_of_pos h₀))
  exact (mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _)
    (by positivity : 0 ≤ Real.pi / 2)).trans_lt (by linarith [Real.pi_pos])

/-- The closed physical radial part of an original observed end stays
in its exact chosen cutout whenever the level set is approached from
inside its nonzero radial part. -/
theorem actual_green_closed_radial_part_subset
    (H : Subgroup Γ) (V : Set ℍ) (hV : IsOpen V)
    (hSat : ∀ g : H, ∀ x, g • x ∈ V ↔ x ∈ V)
    (hFibre : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection Γ x = OrbitSurface.projection Γ y →
      ∃ g : H, g • x = y)
    (J : OrbitSurface Γ → ℝ) (hJ : tsupport J ⊆ OrbitSurface.projection Γ '' V)
    {α : Type*} (p : α → ℍ) (r : α → ℝ) (a b : ℝ) (hab : a < b)
    (hRead : ∀ x, actualGreenEndCutoffLift V J (p x) = physicalEndExteriorCutoff a b (r x)) :
    closure (p '' {x | a < r x}) ⊆ V := by
  apply Subset.trans _ (actual_green_lift_tsupport_subset Γ H V hV hSat hFibre J hJ)
  apply closure_mono
  rintro _ ⟨x,hx,rfl⟩
  exact ((hRead x).symm ▸ actual_physical_cutoff_pos hab hx).ne'

end WP.V5.Spectral.SchulzeExact
