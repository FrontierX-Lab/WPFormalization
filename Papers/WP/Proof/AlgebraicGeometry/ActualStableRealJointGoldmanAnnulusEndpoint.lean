import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusLoop

/-! The length bound determined by one lifted loop in a filled hyperbolic surface. -/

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

theorem annulus_endpoint (B : ℍ → FilledPoint Γ) (hb : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ B)
    (ho : ∀ z, B z ∈ range (oldPoint Γ))
    (a : ℝ) (ha : ∀ z, B (Axial.diagonal a • z) = B z)
    (u p : C(I, ℍ)) (hu : u 1 = Axial.diagonal a • u 0)
    (hp : ∀ t, B (u t) = oldPoint Γ (π₀ (p t)))
    (g : PSL2) (hg : ∀ z, π₀ (g • z) = π₀ z) (he : p 1 = g • p 0) :
    physicalLength g ≤ |a| := by
  obtain ⟨H, hx, hh, ht⟩ := annulus_lift Γ B hb ho (u 0) (p 0) (hp 0)
  have hc := OrbitSurface.projection_isCoveringMap Γ
  have hl : H ∘ u = p := by
    refine hc.eq_of_comp_eq (ht.continuous.comp u.continuous) p.continuous ?_ 0 hx
    funext t
    exact (oldPoint_isOpenEmbedding Γ).injective ((hh (u t)).symm.trans (hp t))
  have hw : H (Axial.diagonal a • u 0) = g • H (u 0) := by
    rw [← hu, hx, ← he]
    exact congrFun hl 1
  have H₁ : H ∘ (fun z : ℍ => Axial.diagonal a • z) = (fun z => g • z) ∘ H := by
    obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective g
    have hg' : Continuous (fun z : ℍ => g • z) := by
      rw [← hA]
      exact (isometry_smul ℍ A).continuous
    refine hc.eq_of_comp_eq (ht.continuous.comp (isometry_smul ℍ _).continuous)
      (hg'.comp ht.continuous) ?_ (u 0) hw
    funext z
    simp only [Function.comp_apply, hg]
    exact (oldPoint_isOpenEmbedding Γ).injective
      ((hh _).symm.trans ((ha z).trans (hh z)))
  have h₀ : BddBelow (range fun z : ℍ => dist z (g • z)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact dist_nonneg
  have hm : physicalLength g ≤ dist (H (axis 0)) (g • H (axis 0)) :=
    csInf_le h₀ ⟨_, rfl⟩
  have hs : H (Axial.diagonal a • axis 0) = g • H (axis 0) := congrFun H₁ _
  rw [← hs] at hm
  refine hm.trans ((schwarz_pick ht _ _).trans ?_)
  rw [diagonal_axis, isometry_axis.dist_eq, zero_add, Real.dist_eq, zero_sub, abs_neg]

end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
