import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStokesPrimitive

/-! An exact differential has zero annular period even for an unbounded primitive. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral Plane
open Physical.Liouville.Puncture

local notation "Ω" => ℂ → ℂ →L[ℝ] ℝ

local notation "P₀" => Physical.Liouville.Puncture.profile

variable {r : ℝ} {f g : ℂ → ℝ}

theorem primitive_dir (hg : ContDiff ℝ ∞ g) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r)
    (hf : ContDiffAt ℝ ∞ f z) (u v : ℂ) :
    dir u (primitive r g f v) z =
      dir u (dir v g) z * f z + dir v g z * dir u f z := by
  have h₁ := ((smooth_dir hg v).differentiable (by simp) z).hasFDerivAt
  have h₂ := (hf.differentiableAt (by simp)).hasFDerivAt
  have he := primitive_in (g := g) (f := f) hz v
  change fderiv ℝ (primitive r g f v) z u = _
  rw [he.fderiv_eq, (h₁.mul h₂).fderiv]
  simp [dir, mul_comm, add_comm]

theorem exact_period (hg : ContDiff ℝ ∞ g) (h₀ : g =ᶠ[𝓝 (0 : ℂ)] 0)
    (h : ∀ z ∈ sphere (0 : ℂ) r, g =ᶠ[𝓝 z] 1)
    (hf : ∀ z ∈ ball (0 : ℂ) r, z ≠ 0 → ContDiffAt ℝ ∞ f z) :
    (∫ z in ball (0 : ℂ) r, exterior g (fderiv ℝ f) z) = 0 := by
  have ht := primitive_smooth hg h₀ h hf
  obtain ⟨h₁, he₁⟩ := Radial.partial_integral (ht 1).1 (ht 1).2 Complex.I
  obtain ⟨h₂, he₂⟩ := Radial.partial_integral (ht Complex.I).1 (ht Complex.I).2 1
  rw [← integral_indicator measurableSet_ball]
  have hv : (∫ z, dir Complex.I (primitive r g f 1) z -
      dir 1 (primitive r g f Complex.I) z) = 0 := by
    unfold dir
    rw [integral_sub h₁ h₂, he₁, he₂, sub_zero]
  refine Eq.trans (integral_congr_ae ?_) hv
  have hn : ∀ᵐ z : ℂ, z ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hn] with z hz
  by_cases he : z ∈ ball (0 : ℂ) r
  · have hc := hg.contDiffAt (x := z)
    have h' : dir Complex.I (dir 1 g) z = dir 1 (dir Complex.I g) z := by
      rw [second_dir hc, second_dir hc, hc.isSymmSndFDerivAt (by simp) Complex.I 1]
    simp only [indicator_of_mem he, primitive_dir hg he (hf z he hz), h', exterior]
    unfold dir
    ring
  have h' (v) := primitive_out (f := f) h he v
  simp [indicator_of_notMem he, dir, (h' 1).fderiv_eq, (h' Complex.I).fderiv_eq]

theorem exact_eventually (hr : 0 < r)
    (hf : ∀ z ∈ ball (0 : ℂ) r, z ≠ 0 → ContDiffAt ℝ ∞ f z) :
    ∀ᶠ m : ℕ in atTop, (∫ z in ball (0 : ℂ) r,
      exterior (annulus (m + 1)) (fderiv ℝ f) z) = 0 := by
  have h₀ : 0 ∉ sphere (0 : ℂ) r := by simp [hr.ne]
  filter_upwards [annulus_away (isCompact_sphere (0 : ℂ) r) h₀] with m h
  exact exact_period (annulus_smooth (by positivity)) (annulus_zero (by positivity)) h hf

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes
