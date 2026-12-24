import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskLabel

/-! Register the chosen terminal lift and retain its actual moduli point. -/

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


namespace DiskTurn

open scoped unitInterval Pointwise
variable {M : Type} [TopologicalSpace M] [T2Space M]
variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
variable (E : CompleteSurface R.val ≃ₜ M)
local notation "p" => E ∘ referenceProjection R
local notation "Word" => Deck R.val
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val

variable {a : PSLAxis R.val} (s : CutSides a) (φ : ℂ → M) (hφ : _root_.Topology.IsOpenEmbedding φ)
variable (ρ : Circle ≃ₜ Circle)
variable (hr : ∀ u : I, E (referenceProjection R (a.axis (u.val * a.period))) =
    φ (ρ (circleParam u.val)))

open WP.V5.Local.BorderedWP WP.V5.Local.WPSource WP.V5.GenuineChildCut
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.BoundaryRelabelProposal
open Physical Physical.Origin Physical.Holonomy.Goldman.Periods Reflection Filling.Developing.Mirror
open WP.Geometry.HyperbolicModel
local notation "π₀" => OrbitSurface.projection (Δ₀)
local notation "Raw" => BorderedWP.MarkedRepresentation P 0

variable (J : M ≃ₜ M) (l : ℍ ≃ₜ ℍ)
    (hfinal : ∀ i, ⇑J =ᶠ[𝓝 (E (referenceCentre P i))] id)
    (hl : ∀ z, E (referenceProjection R (l z)) = J (E (referenceProjection R z)))


omit [T2Space M] in
include hfinal hl in
theorem deck_change (i : Fin n) :
    ∃ A : MulAut Word, GeometricMarkingChange P A ∧
      ∀ (b : Word) z, l ((b : PSL2) • z) = (A b : PSL2) • l z := by
  obtain ⟨A,L,hA,hL,he⟩ := lift_label P E J l hfinal hl i
  obtain ⟨d,hd⟩ := read_eq E ((hL UpperHalfPlane.I).trans (hl _).symm)
  have H : (fun z => (d : PSL2) • L z) = l := by
    apply (reference_cover R E).eq_of_comp_eq
      (((isometry_smul ℍ (d : PSL2)).continuous).comp L.continuous) l.continuous _ _ hd
    funext z
    apply Subtype.ext
    change E (referenceProjection R ((d : PSL2) • L z)) = E (referenceProjection R (l z))
    rw [projection_deck]
    exact (hL _).trans (hl _).symm
  refine ⟨MulAut.conj d * A,geometricMarkingChange_mul P (geometricMarkingChange_conj P d) hA,
    fun b z => ?_⟩
  rw [← H]
  change (d : PSL2) • L ((b : PSL2) • z) =
    ((d * A b * d⁻¹ : Word) : PSL2) • ((d : PSL2) • L z)
  simp only [he,Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_smul_smul]

theorem change_rule (A : MulAut Word) (hA : GeometricMarkingChange P A) (u : Raw) :
    ∃ v : Raw, toModuli u = toModuli v ∧ ∀ b, v.val.hom b = u.val.hom (A b) := by
  let B := actualGeometricMarkingGroup P
  let a : B.geometricAut := ⟨A,(B.geometric_mem _).mpr hA⟩
  let v : Raw :=
    ⟨_,(actual_zero_mixedAdmissible_iff P _).mpr
      (precompose_admissible P B a⁻¹ (completeMarking u))⟩
  have he (b) : v.val.hom b = u.val.hom (A b) := rfl
  refine ⟨v,Quot.sound ⟨A,hA,1,fun b => ?_⟩,he⟩
  simp only [he,inv_one,one_mul,mul_one]

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
