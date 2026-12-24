import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingDiskMove

/-! A single sequence of source points develops to true translated points in every target. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling.Developing

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel

local notation "SL₂" => SL(2, ℝ)
local notation "i₀" => UpperHalfPlane.I
local notation "Disk" => Metric.ball (0 : ℂ) 1
variable (S T : SL(2, ℝ)) (F₀ F : ℍ ≃ₜ ℍ) {b : ℍ}

open WP.V5.Local.BasedCarrier

variable {R : CofiniteSurfaceGroup} {ρ₀ ρ : FN.Representation R}
    {A₀ A : SL(2, ℝ)} {a : Deck R.val}
    (b : ℍ) (h₀ : ∀ (c : Deck R.val) z, F₀ ((c : PSL2) • z) = ρ₀.hom c • F₀ z)
    (h : ∀ (c : Deck R.val) z, F ((c : PSL2) • z) = ρ.hom c • F z)

include h in
theorem marking_power (hA : proj A = ρ.hom a) (j : ℕ) (z : ℍ) :
    F (((a ^ j : Deck R.val) : PSL2) • z) = A ^ j • F z := by
  rw [h, map_pow, ← hA, ← map_pow]
  exact mk_smul _ _

include h₀ in
theorem diskOrbit_lift (hA₀ : proj A₀ = ρ₀.hom a) (i : Fin 4) :
    F₀.symm (S • UpperHalfPlane.ofComplex (inverseCayley (diskOrbit S A₀ b i))) =
      ((a ^ i.val : Deck R.val) : PSL2) • F₀.symm b := by
  apply F₀.injective
  rw [F₀.apply_symm_apply, diskOrbit_source, marking_power F₀ h₀ hA₀, F₀.apply_symm_apply]

include h₀ in
theorem diskOrbit_reference (hA₀ : proj A₀ = ρ₀.hom a) (i : Fin 4) :
    referenceProjection R
      (F₀.symm (S • UpperHalfPlane.ofComplex (inverseCayley (diskOrbit S A₀ b i)))) =
        referenceProjection R (F₀.symm b) := by
  rw [diskOrbit_lift S F₀ b h₀ hA₀, projection_deck]

include h₀ h in
theorem diskMove_orbit (hA₀ : proj A₀ = ρ₀.hom a) (hA : proj A = ρ.hom a)
    (i : Fin 4) :
    diskMove S T F₀ F (diskOrbit S A₀ b i) = cayley (T • (A ^ i.val • F (F₀.symm b))) := by
  rw [diskMove, diskOrbit_lift S F₀ b h₀ hA₀, marking_power F h hA]

include h₀ in
theorem diskOrbit_ne (ha : a ≠ 1) (hA₀ : proj A₀ = ρ₀.hom a) :
    diskOrbit S A₀ b 1 ≠ diskOrbit S A₀ b 0 ∧ diskOrbit S A₀ b 3 ≠ diskOrbit S A₀ b 2 := by
  let _ : IsCancelSMul (Deck R.val) ℍ :=
    native_free_of_torsionFree _ R.val.property.2
  have hn (i j : Fin 4) (hij : i.val = j.val + 1) :
      diskOrbit S A₀ b i ≠ diskOrbit S A₀ b j := by
    intro he
    have hs := congrArg
      (fun z => F₀.symm (S • UpperHalfPlane.ofComplex (inverseCayley z))) he
    rw [diskOrbit_lift S F₀ b h₀ hA₀, diskOrbit_lift S F₀ b h₀ hA₀] at hs
    change (a ^ i.val) • F₀.symm b = (a ^ j.val) • F₀.symm b at hs
    rw [hij, pow_succ', mul_smul] at hs
    exact ha (IsCancelSMul.eq_one_of_smul hs)
  exact ⟨hn 1 0 rfl, hn 3 2 rfl⟩

include h₀ in
theorem diskMove_orbit_ne (ha : a ≠ 1) (hA₀ : proj A₀ = ρ₀.hom a) :
    let f := diskMove S T F₀ F ∘ diskOrbit S A₀ b
    f 1 ≠ f 0 ∧ f 3 ≠ f 2 := by
  obtain ⟨H, hH⟩ := diskMove_homeo S T F₀ F
  let z (i) : Disk := ⟨diskOrbit S A₀ b i, by
    rw [Metric.mem_ball, dist_zero_right]
    exact diskOrbit_mem _ _ _ _⟩
  have hn (i j : Fin 4) (hij : diskOrbit S A₀ b i ≠ diskOrbit S A₀ b j) :
      diskMove S T F₀ F (diskOrbit S A₀ b i) ≠ diskMove S T F₀ F (diskOrbit S A₀ b j) := by
    intro he
    have h : H (z i) = H (z j) :=
      Subtype.ext ((hH (z i)).trans (he.trans (hH (z j)).symm))
    exact hij (congrArg Subtype.val (H.injective h))
  obtain ⟨h₁, h₂⟩ := diskOrbit_ne S F₀ b h₀ ha hA₀
  exact ⟨hn 1 0 h₁, hn 3 2 h₂⟩

end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
