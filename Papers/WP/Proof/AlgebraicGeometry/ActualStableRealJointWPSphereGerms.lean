import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereExtension

/-! The motion is analytic near the fixed point at infinity and all translation germs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.Geometry.ComponentStability WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open scoped WP.Geometry.NonzeroProjectiveLine
variable {n : ℕ} (hr : 2 < 2 * 0 + n)

namespace Sphere

open WP.Topology Set Physical.Holonomy.Goldman.Periods.Filling
variable (C D : StableMarkedCurveFamily G₀ 0 n)
  [Smooth C.prestable.projection] [Smooth D.prestable.projection]

theorem infinity_germ (H : Surface hr C ≃ₜ Surface hr D) (g : ℂ → ℂ)
    (h : ∀ z, H (loc hr C false z) = loc hr D false (g z))
    (hi : H (loc hr C true 0) = loc hr D true 0)
    (K : Set ℂ) (hK : IsCompact K) (hg : ∀ z ∉ K, g z = z) :
    ∀ᶠ x in 𝓝 (loc hr C true 0), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ H x := by
  let p := loc hr C true 0
  let q := loc hr D true 0
  let T := (plane hr C).trans (plane hr D).symm
  obtain ⟨J, hj, he⟩ := puncture_extension p q T
  let V := (loc hr C false '' K)ᶜ
  have hv : IsOpen V := (hK.image (loc_analytic hr C false).continuous).isClosed.isOpen_compl
  have hp : p ∈ V := by
    rintro ⟨z, _, hz⟩
    exact loc_ne hr C z hz
  have hV : EqOn H J V := by
    intro x hx
    rcases cover hr C x with ⟨z, rfl⟩ | rfl
    · have hz : z ∉ K := fun hz => hx ⟨z, hz, rfl⟩
      rw [h, hg _ hz]
      have hk := he ((plane hr C).symm z)
      change J (loc hr C false z) = loc hr D false (plane hr C ((plane hr C).symm z)) at hk
      rwa [eq_comm, (plane hr C).apply_symm_apply] at hk
    · exact hi.trans hj.symm
  filter_upwards [hv.eventually_mem hp] with x hx
  exact ((J.contMDiff x).of_le (by simp)).congr_of_eventuallyEq
    ((hv.eventually_mem hx).mono fun _ hy => hV hy)

theorem translation_germ (H : Surface hr C ≃ₜ Surface hr D) (g : ℂ → ℂ)
    (h : ∀ z, H (loc hr C false z) = loc hr D false (g z))
    (z t : ℂ) (hg : ∀ᶠ w in 𝓝 z, g w = w + t) :
    ∀ᶠ x in 𝓝 (loc hr C false z), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ H x := by
  have hc := (read_analytic hr C false z).continuousAt
  rw [ContinuousAt, read_loc] at hc
  filter_upwards [hc.eventually (eventually_eventually_nhds.mpr hg),
    isClosed_singleton.isOpen_compl.eventually_mem (loc_ne hr C z)] with x hx hne
  obtain ⟨u, rfl⟩ := (loc_range hr C false x).mpr hne
  rw [read_loc] at hx
  apply finite_germ hr C D H g h
  have ha : ContDiffAt ℂ ∞ (fun w : ℂ => w + t) u := contDiffAt_id.add contDiffAt_const
  exact ha.contMDiffAt.congr_of_eventuallyEq hx

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
