import Papers.WP.Proof.Geometry.HoroballPeriodStrip
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalGreenPeriodization

/-! The separated comparison uses the original complete cyclic Green
operator. Its integer periodization is expressed in literal deck frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis

private noncomputable def originalPowerEquiv (g : SL(2,ℝ))
    (hg : Function.Injective (fun n : ℤ => g ^ n)) : ℤ ≃ Subgroup.zpowers g :=
  Equiv.ofBijective (fun n => ⟨g ^ n, Subgroup.mem_zpowers_iff.mpr ⟨n,rfl⟩⟩)
    ⟨fun _ _ h => hg (congrArg Subtype.val h), fun a => by
      obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp a.property
      exact ⟨n,Subtype.ext hn⟩⟩

/-- The true elementary quotient Green row is the integer translates by
the actual primitive generator, including its identity term. -/
theorem original_cyclic_green_projection_zpow (g : SL(2,ℝ))
    (hg : Function.Injective (fun n : ℤ => g ^ n)) (s : ℂ) (x y : ℍ) :
    orbitHyperbolicGreenKernel (Subgroup.zpowers g) s
        (OrbitSurface.projection (Subgroup.zpowers g) x)
        (OrbitSurface.projection (Subgroup.zpowers g) y) =
      ∑' n : ℤ, freeHyperbolicGreenProfile s (dist x (g ^ n • y)) := by
  rw [orbit_hyperbolic_green_projection]
  unfold periodizedHyperbolicGreenKernel
  exact ((originalPowerEquiv g hg).tsum_eq _).symm

/-- The literal unit-width original cusp point in the area coordinate. -/
def originalCuspAreaPoint (a t : ℝ) (ha : 0 < a) : ℍ :=
  ⟨⟨t,a⁻¹⟩, inv_pos.mpr ha⟩

/-- In the actual signed cusp frame, original cyclic periodization has
exactly the physical area-coordinate cylinder kernel at zero waist. -/
theorem original_parabolic_cyclic_green_area (g P : SL(2,ℝ)) (d : ℝ) (hd : d ≠ 0)
    (hForm : inFrame P g = unipotent d ∨ inFrame P g = -unipotent d)
    (s : ℂ) (a b t v : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let q := OrbitSurface.projection (Subgroup.zpowers g)
    orbitHyperbolicGreenKernel (Subgroup.zpowers g) s
      (q (P • originalCuspAreaPoint a t ha)) (q (P • originalCuspAreaPoint b v hb)) =
      ∑' n : ℤ, freeHyperbolicResolventKernel s
        (a*b*(t-v-n*d)^2 + (a-b)^2/(a*b)) := by
  dsimp only
  let x := originalCuspAreaPoint a t ha
  let y := originalCuspAreaPoint b v hb
  have hPow : Function.Injective (fun n : ℤ => g^n) := by
    intro i j hij
    have h := congrArg (fun h : SL(2,ℝ) => h • (P • y)) hij
    change g^i • (P • y) = g^j • (P • y) at h
    rw [framed_parabolic_zpow P g d hForm, framed_parabolic_zpow P g d hForm] at h
    have h' := (isometry_smul ℍ P).injective h
    have hX := congrArg (fun z : ℍ => z.re) h'
    change (i : ℝ)*d + y.re = (j : ℝ)*d + y.re at hX
    exact_mod_cast (mul_right_cancel₀ hd (add_right_cancel hX))
  rw [original_cyclic_green_projection_zpow g hPow]
  apply tsum_congr
  intro n
  rw [framed_parabolic_zpow P g d hForm, (isometry_smul ℍ P).dist_eq]
  simp only [freeHyperbolicGreenProfile]
  congr 1
  change 2 * (Real.cosh (dist x (((n : ℝ)*d) +ᵥ y)) - 1) = _
  rw [UpperHalfPlane.cosh_dist']
  simp only [UpperHalfPlane.vadd_re,UpperHalfPlane.vadd_im]
  change 2 * (((t - ((n : ℝ)*d+v))^2 + a⁻¹^2 + b⁻¹^2) / (2 * a⁻¹ * b⁻¹) - 1) = _
  field_simp [ha.ne',hb.ne']
  <;> ring

end WP.V5.Spectral.SchulzeExact
