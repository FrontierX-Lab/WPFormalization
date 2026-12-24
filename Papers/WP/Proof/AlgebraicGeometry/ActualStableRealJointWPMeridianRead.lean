import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianMonodromy

/-! The exact length and twist readings of the developed pair at one full revolution. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

open WP.CircleLift

open scoped Manifold ContDiff UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.BorderedSource WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph lift_action)
open WP.Topology.PlanarJordanBridge
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing

variable {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val 4)
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val
local notation "Root" => referenceCentre P (Fin.last 3)
local notation "Base" => Physical.Holonomy.Goldman.Periods.Filling.punctured (Root)

open scoped unitInterval Pointwise
variable {M : Type} [TopologicalSpace M] (E : CompleteSurface R.val ≃ₜ M)
local notation "p" => E ∘ referenceProjection R
local notation "Word" => Deck R.val

open WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open Physical Physical.Origin Physical.Holonomy.Goldman.Periods
variable [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
local notation "Raw" => MarkedRepresentation P 0

def Developed (P : PeripheralSystem R.val 4)
    (E : CompleteSurface R.val ≃ₜ M) (u : MarkedRepresentation P 0) : Prop :=
  ∃ H : ℍ ≃ₜ ℍ, (∀ (d : Word) z, H ((d : PSL2) • z) = u.val.hom d • H z) ∧
    ContractsEnds H Δ₀ ∧
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ ((E ∘ referenceProjection R) ∘ H.symm)

theorem develop (hE : ∀ i, ∀ᶠ w in 𝓝 (referenceCentre P i), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ E w) :
    ∃ u : Raw, Developed P E u := by
  obtain ⟨ρ, F, ha, ho, hf, hu⟩ := marking P (by decide) E hE
  have h := marked_ends P F hu
  exact ⟨⟨ρ,(actual_zero_mixedAdmissible_iff P ρ).mpr (admissible P ρ F ha ho h)⟩,F,ha,h,hf⟩

theorem word (E' : CompleteSurface R.val ≃ₜ M) (u v : Raw)
    (hu : Developed P E u) (hv : Developed P E' v)
    (l : ℍ ≃ₜ ℍ) (hl : ∀ z, p (l z) = E' (referenceProjection R z)) :
    ∃ k : PSL2, ∀ w d : Word, (∀ x, l ((w : PSL2) • x) = (d : PSL2) • l x) →
      v.val.hom w = k * u.val.hom d * k⁻¹ := by
  obtain ⟨H,hH,_,ha⟩ := hu
  obtain ⟨K,hK,hb,hc⟩ := hv
  obtain ⟨k,hk⟩ := common_psl v E E' H K l hK hb ha hc hl
  refine ⟨k,fun w d h => ?_⟩
  apply WP.V5.IntrinsicLift.psl_eq_of_agree_open _ _ univ isOpen_univ univ_nonempty
  intro y _
  obtain ⟨x,rfl⟩ := K.surjective y
  rw [←hK,hk,h,hH,mul_smul,mul_smul,hk,inv_smul_smul]

variable {D : ReferencePants R P 0} (F : ClassicalFNCoordinates D 0)
    (i : Fin (WP.dimension 0 4))

theorem twist_read (E' : CompleteSurface R.val ≃ₜ M) (u v : Raw)
    (hu : Developed P E u) (hv : Developed P E' v)
    (l : ℍ ≃ₜ ℍ) (hl : ∀ z, p (l z) = E' (referenceProjection R z))
    (h₁ : ∀ w ∈ componentStabilizer (D.axis i) (D.sides i).left, ∀ x : ℍ,
      l ((w : PSL2) • x) = (w : PSL2) • l x)
    (h₂ : ∀ w ∈ componentStabilizer (D.axis i) (D.sides i).right, ∀ x : ℍ,
      l ((w : PSL2) • x) =
        (((D.axis i).deck⁻¹ * w * (D.axis i).deck : Word) : PSL2) • l x) :
    let q := toMarkedClass u
    let q' := toMarkedClass v
    let L := cuff D i
    let T y := raw (intrinsicFN F) y i
    L q' = L q ∧ T q' = T q - L q := by
  obtain ⟨k,h⟩ := word P E E' u v hu hv l hl
  have ht := full_turn F i u v k (fun w hw => h w _ (h₁ w hw))
    (fun w hw => h w _ (h₂ w hw))
  exact ⟨ht.1,ht.2.1⟩

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
