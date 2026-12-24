import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusEndpoint

/-! Modulus bound for a waist on a uniformly marked filled surface. -/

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

open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Local.BorderedSource WP.V5.Spectral.ParabolicPairProof

open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open scoped Real
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Spectral.ActualCuspCountProof
open scoped unitInterval
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π₀" => OrbitSurface.projection Γ

open WP.Topology.PlanarJordanBridge
local notation "S₁" => Metric.sphere (0 : ℂ) 1

open Function.Periodic
variable {r R d L h : ℝ}

open WP.V5.Local.WPSource
variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
    {n : ℕ} {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
    (ρ : BorderedWP.MarkedRepresentation P 0)
local notation "G₀" => BorderedWP.markedImage ρ
local notation "Δ₀" => linearGroup G₀
local notation "π₁" => OrbitSurface.projection Δ₀

theorem marked_annulus (E : CompleteSurface G.val ≃ₜ M) (F : ℍ ≃ₜ ℍ)
    (he : ∀ (a : Deck G.val) z, F ((a : PSL2) • z) = ρ.val.hom a • F z)
    (h : ContractsEnds F (linearGroup G.val))
    (ha : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ ((E ∘ referenceProjection G) ∘ F.symm))
    (hr : 0 < r) (hd : r < d) (hR : d < R)
    (φ : ℂ → M)
    (hφ : ∀ z, r < ‖z‖ → ‖z‖ < R → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ φ z)
    (ho : ∀ z, r < ‖z‖ → ‖z‖ < R → ∀ i, φ z ≠ E (referenceCentre P i))
    (e : S₁ ≃ₜ S₁) (a : Deck G.val) (p : C(I, ℍ))
    (hp : ∀ t, E (referenceProjection G (p t)) = φ (d * (e (circleParam t) : ℂ)))
    (ht : p 1 = (a : PSL2) • p 0) :
    physicalLength (ρ.val.hom a) ≤ annulusPeriod r R := by
  obtain ⟨K, hk, hw⟩ := projected_filling ρ E F he h ha
  let B := K ∘ φ ∘ annulusMap r R
  have hn := annulus_range hr (hd.trans hR)
  have hb : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ B := by
    intro z
    have h₁ := hφ _ (hn z).1 (hn z).2
    exact ((K.contMDiff _).of_le (by simp)).comp z (h₁.comp z (annulus_smooth r R z))
  have hu (z : ℍ) : B z ∈ range (oldPoint Δ₀) := by
    apply (ordinary_iff ρ).mpr
    intro i hi
    rw [← hk] at hi
    exact ho _ (hn z).1 (hn z).2 i (K.injective hi)
  obtain ⟨b, u, h₁, h₂, h₃, h₄⟩ := annulus_loop hr hd hR e
  let Q : C(I, ℍ) := ⟨fun t => F (p t), F.continuous.comp p.continuous⟩
  refine le_trans (annulus_endpoint Δ₀ B hb hu b ?_ u Q h₂ ?_ (ρ.val.hom a) ?_ ?_) h₁
  · intro z
    simp only [B, Function.comp_apply, h₄]
  · intro t
    simp only [B, Function.comp_apply, h₃, ← hp, hw]
    rfl
  · intro z
    obtain ⟨c, hc⟩ := (projected_deck ρ).mp (show ρ.val.hom a ∈ ρ.val.hom.range from ⟨a, rfl⟩)
    rw [← hc]
    exact OrbitSurface.projection_smul Δ₀ c z
  change F (p 1) = ρ.val.hom a • F (p 0)
  rw [ht, he]

end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
