import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusGerm

/-! The same projective frame for all marked lift comparisons. -/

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

theorem marked_rigid (W : ℍ ≃ₜ ℍ)
    (B : ℍ → FilledPoint Γ) (hb : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ B)
    (hh : ∀ z, B z = oldPoint Γ (π₀ (W z))) :
    ∃ k : PSL2, ∀ z, W z = k • z := by
  obtain ⟨H, hx, he, ht⟩ := annulus_lift Γ B hb (fun z => ⟨_, (hh z).symm⟩)
    i₀ (W i₀) (hh i₀)
  have hs : H = W := by
    refine (OrbitSurface.projection_isCoveringMap Γ).eq_of_comp_eq
      ht.continuous W.continuous ?_ i₀ hx
    funext z
    exact (oldPoint_isOpenEmbedding Γ).injective ((he z).symm.trans (hh z))
  rw [hs] at ht
  obtain ⟨h₁, h₂⟩ := removable_equivalence W ∅ finite_empty (fun z _ => ht z)
  obtain ⟨A, ha⟩ := Physical.Disc.half_plane_rigidity W h₁ h₂
  exact ⟨proj A, ha⟩

theorem common_psl (E E' : CompleteSurface G.val ≃ₜ M) (H K j : ℍ ≃ₜ ℍ)
    (he : ∀ (a : Deck G.val) z, K ((a : PSL2) • z) = ρ.val.hom a • K z)
    (h : ContractsEnds K (linearGroup G.val))
    (hH : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ ((E ∘ referenceProjection G) ∘ H.symm))
    (hK : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ ((E' ∘ referenceProjection G) ∘ K.symm))
    (hj : ∀ z, E (referenceProjection G (j z)) = E' (referenceProjection G z)) :
    ∃ k : PSL2, ∀ z, K z = k • H (j z) := by
  obtain ⟨D, _, hd⟩ := projected_filling ρ E' K he h hK
  let W := H.symm.trans (j.symm.trans K)
  let B := D ∘ (E ∘ referenceProjection G) ∘ H.symm
  have hb : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ B := (D.contMDiff.of_le (by simp)).comp hH
  have hh (z) : B z = oldPoint Δ₀ (π₁ (W z)) := by
    change D (E (referenceProjection G (H.symm z))) =
      oldPoint Δ₀ (π₁ (K (j.symm (H.symm z))))
    rw [← hd, ← hj, j.apply_symm_apply]
  obtain ⟨k, hk⟩ := marked_rigid Δ₀ W B hb hh
  refine ⟨k, fun z => ?_⟩
  rw [← hk]
  simp only [W, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]

end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
