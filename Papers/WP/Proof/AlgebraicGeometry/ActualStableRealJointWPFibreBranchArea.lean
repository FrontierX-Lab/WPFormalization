import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFilledUniformization
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreArea
import Papers.WP.Proof.Geometry.CayleyAreaChange

/-! Area on a branch of a conformal parameter with injective projection. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function _root_.Topology MeasureTheory
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped UpperHalfPlane MatrixGroups Topology Manifold ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open Physical.Liouville
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex

namespace Surface

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π" => OrbitSurface.projection Γ
local notation "O" => oldPoint Γ
local notation "μ" => OrbitSurface.area Γ
local notation "U" => OpenPartialHomeomorph (FilledPoint Γ) ℂ

theorem projected_area {s : Set ℂ} (hs : MeasurableSet s)
    (hu : ∀ z ∈ s, 0 < z.im)
    (hi : InjOn (fun z : ℂ => π (UpperHalfPlane.ofComplex z)) s) :
    μ ((fun z : ℂ => π (UpperHalfPlane.ofComplex z)) '' s) =
      ∫⁻ z in s, ENNReal.ofReal (1 / z.im ^ 2) := by
  let V := UpperHalfPlane.coe ⁻¹' s
  have hV : MeasurableSet V := UpperHalfPlane.measurable_coe hs
  have hI : InjOn (π) V := by
    intro x hx y hy he
    apply UpperHalfPlane.coe_injective
    apply hi hx hy
    simpa only [UpperHalfPlane.ofComplex_apply] using he
  have hS : UpperHalfPlane.coe '' V = s := by
    refine Subset.antisymm (image_preimage_subset _ _) ?_
    intro z hz
    have h : (UpperHalfPlane.ofComplex z : ℂ) = z :=
      congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hu z hz))
    exact ⟨UpperHalfPlane.ofComplex z,show (UpperHalfPlane.ofComplex z : ℂ) ∈ s from by rwa [h],h⟩
  have he : (fun z : ℂ => π (UpperHalfPlane.ofComplex z)) '' s = π '' V := by
    rw [← hS,image_image]
    simp only [UpperHalfPlane.ofComplex_apply]
  rw [he,OrbitSurface.area_image Γ hV hI, UpperHalfPlane.volume_eq_lintegral, hS]
  simp_rw [WP.Geometry.HyperbolicArea.density_eq_ofReal]

theorem local_pullback_area {f : ℂ → FilledPoint Γ} {a : ℂ → ℂ} {s : Set ℂ}
    (hs : MeasurableSet s) (hi : InjOn f s)
    (ha : ∀ z ∈ s, PullMetric (areaLog f z) a z ∧ ∃ u : ℍ, ↑u = a z ∧ f z = O (π u)) :
    μ (O ⁻¹' (f '' s)) = ∫⁻ z in s, ENNReal.ofReal (2 * Real.exp (areaLog f z)) := by
  let b := fun z : ℂ => π (UpperHalfPlane.ofComplex z)
  have hB (z) (hz : z ∈ s) : f z = O (b (a z)) := by
    obtain ⟨u,hu,he⟩ := (ha z hz).2
    rw [← hu,he, show b (u : ℂ) = π u by simp only [b,UpperHalfPlane.ofComplex_apply]]
  have hi' : InjOn a s := fun x hx y hy h =>
    hi hx hy (by rw [hB x hx,hB y hy,h])
  have hI : InjOn b (a '' s) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
    exact congrArg a (hi hx hy (by rw [hB x hx,hB y hy,h]))
  have hS : O ⁻¹' (f '' s) = b '' (a '' s) := by
    rw [image_image]
    ext p
    constructor
    · rintro ⟨x,hx,he⟩
      exact ⟨x,hx,(oldPoint_isOpenEmbedding Γ).injective ((hB x hx).symm.trans he)⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,hB x hx⟩
  have hD (z) (hz : z ∈ s) := (ha z hz).1.2.1
  have hM : MeasurableSet (a '' s) :=
    hs.image_of_continuousOn_injOn (fun z hz => (hD z hz).continuousAt.continuousWithinAt) hi'
  have hU : ∀ w ∈ a '' s, 0 < w.im := by
    rintro _ ⟨z,hz,rfl⟩
    exact (ha z hz).1.1
  let L (z) := (ContinuousLinearMap.toSpanSingleton ℂ (deriv a z)).restrictScalars ℝ
  have hd : ∀ z ∈ s, HasFDerivWithinAt a (L z) s z := fun z hz =>
    ((hD z hz).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  rw [hS, projected_area hM hU hI,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hd hi']
  apply setLIntegral_congr_fun hs
  intro z hz
  have hdet : (L z).det = Complex.normSq (deriv a z) := by
    simp [L,ContinuousLinearMap.det,LinearMap.det_restrictScalars, Algebra.norm_complex_eq]
  dsimp only
  rw [hdet,abs_of_nonneg (Complex.normSq_nonneg _),← ENNReal.ofReal_mul (Complex.normSq_nonneg _),
    ← (ha z hz).1.2.2]
  have hp := (ha z hz).1.1
  congr 1
  field_simp

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
