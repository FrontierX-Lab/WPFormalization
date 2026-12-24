import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralDisplacementCutoffPeriodization
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MarkedPrimitiveStability

/-! A genuine displacement cutoff on an embedded original end is
exactly the finite maximum over its original deck conjugates. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped NNReal MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Spectral.FunnelWaistBorel

private theorem literal_marked_conj_displacement (s : ℝ≥0) (g h : FreeGroup Bool) (x : ℍ) :
    dist x (wordMatrix (s : ℝ) (h*g*h⁻¹) • x) =
      dist ((wordMatrix (s : ℝ) h)⁻¹ • x)
        (wordMatrix (s : ℝ) g • ((wordMatrix (s : ℝ) h)⁻¹ • x)) := by
  let A := wordMatrix (s : ℝ) h
  let B := wordMatrix (s : ℝ) g
  have hWord : wordMatrix (s : ℝ) (h*g*h⁻¹) = A*B*A⁻¹ := by
    simp only [wordMatrix,map_mul,map_inv,A,B]
  rw [hWord,← (isometry_smul ℍ A⁻¹).dist_eq]
  rw [← mul_smul,show A⁻¹*(A*B*A⁻¹) = B*A⁻¹ by group,mul_smul]

/-- If the same original radial profile represents the actual cutoff
on the end, and vanishes off its lifted region, the pulled-back cutoff
is given by the maximum of precisely that marked primitive's translates. -/
theorem literal_end_cutoff_projection_periodization
    (s : ℝ≥0) (g : FreeGroup Bool) (U V : Set ℍ) (profile : ℝ≥0 × ℝ → ℝ≥0)
    (χ : OrbitSurface (sourceGroup s) → ℝ≥0)
    (hInv : ∀ a : sourceGroup s, ∀ x ∈ U, a • x ∈ U)
    (hOn : ∀ x ∈ U, x ∈ V → χ (OrbitSurface.projection (sourceGroup s) x) =
      profile (s,dist x (wordMatrix (s : ℝ) g • x)))
    (hOffLift : ∀ x ∈ U, x ∉ V → profile (s,dist x (wordMatrix (s : ℝ) g • x)) = 0)
    (hOff : ∀ q ∉ OrbitSurface.projection (sourceGroup s) '' V, χ q = 0) (z : ℍ) (hz : z ∈ U) :
    literalDisplacementCutoff g (fun p => profile (p.1.1,p.2)) (s,z) = χ (OrbitSurface.projection (sourceGroup s) z) := by
  classical
  let Γ := sourceGroup s
  let q := OrbitSurface.projection Γ
  let e := originalWordEquiv s
  have hRead (h : FreeGroup Bool) (x : ℍ) : q ((wordMatrix (s : ℝ) h)⁻¹ • x) = q x := by
    change q ((e h)⁻¹ • x) = q x
    exact OrbitSurface.projection_smul Γ (e h)⁻¹ x
  apply literal_displacement_cutoff_eq
  · intro w hw
    obtain ⟨h,hh⟩ := isConj_iff.mp hw.symm
    rw [← hh,literal_marked_conj_displacement]
    let x := (wordMatrix (s : ℝ) h)⁻¹ • z
    change profile (s,dist x (wordMatrix (s : ℝ) g • x)) ≤ χ (q z)
    have hxU : x ∈ U := hInv (e h)⁻¹ z hz
    by_cases hx : x ∈ V
    · rw [← hOn x hxU hx]
      change χ (q x) ≤ χ (q z)
      rw [show q x = q z from hRead h z]
    · rw [hOffLift x hxU hx]
      exact bot_le
  · intro hn
    have hQ : q z ∈ q '' V := by by_contra h; exact hn (hOff _ h)
    obtain ⟨x,hx,hxQ⟩ := hQ
    obtain ⟨k,hk⟩ := (OrbitSurface.projection_eq_iff Γ x z).mp hxQ
    obtain ⟨h,rfl⟩ := e.surjective k
    have hxz : (wordMatrix (s : ℝ) h)⁻¹ • z = x := by
      change (e h)⁻¹ • z = x
      rw [← hk,inv_smul_smul]
    have hxU : x ∈ U := hxz ▸ hInv (e h)⁻¹ z hz
    refine ⟨h*g*h⁻¹,(isConj_iff.mpr ⟨h,rfl⟩).symm,?_⟩
    rw [literal_marked_conj_displacement,hxz,← hOn x hxU hx]
    exact congrArg χ hxQ

end WP.V5.Spectral.SchulzeExact
