import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeckCentralizer

/-! A global lift of a map of the ordinary quotient is unique up to one deck translation. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local WP.V5.Local.Representation

namespace Physical.Holonomy.Goldman.Periods

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open Function.Periodic
open scoped UpperHalfPlane Manifold

namespace Filling
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift


open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.FN
open WP.V5.Spectral.ActualCuspCountProof

open WP.V5.Local.WPSource
open WP.V5.GenuineChildCut

variable {g n : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
    {D : ReferencePants R P g} (ρ : BorderedWP.MarkedRepresentation P 0)
local notation "G₀" => BorderedWP.markedImage ρ
local notation "Δ₀" => linearGroup G₀


open WP.V5.Local.BorderedSource WP.V5.Spectral.PantsConjugacyProof
open WP.Geometry.HyperbolicModel.Axial
local notation "q₀" => (QuotientGroup.mk' _ : SL₂ →* PSL2)
local notation "π₀" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ₀

theorem same_projection (α β : SL₂) :
    (∀ z : ℍ, π₀ (α • z) = π₀ (β • z)) ↔
      ∃ d : Deck R.val, q₀ β = ρ.val.hom d * q₀ α := by
  constructor
  · intro he
    obtain ⟨c, hc⟩ := (WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff Δ₀ _ _).mp
      (he UpperHalfPlane.I)
    have hm : q₀ c.val ∈ ρ.val.hom.range := (projected_deck ρ).mpr ⟨c, rfl⟩
    obtain ⟨d, hd⟩ := hm
    have ho : π₀ ∘ (fun z : ℍ => c.val • (α • z)) = π₀ ∘ (fun z : ℍ => β • z) := by
      funext z
      exact (WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul Δ₀ c _).trans (he z)
    have hp := (WP.Geometry.HyperbolicModel.OrbitSurface.projection_isCoveringMap Δ₀).eq_of_comp_eq
      ((isometry_smul ℍ c.val).continuous.comp (isometry_smul ℍ α).continuous)
      (isometry_smul ℍ β).continuous ho UpperHalfPlane.I hc
    refine ⟨d, ?_⟩
    rw [hd]
    apply WP.V5.Local.Joint.pslToIsometryHom_injective
    apply IsometryEquiv.ext
    intro z
    rw [WP.V5.Local.Joint.pslToIsometryHom_apply,
      WP.V5.Local.Joint.pslToIsometryHom_apply, mul_smul]
    exact (congrFun hp z).symm
  · rintro ⟨d, hd⟩ z
    obtain ⟨c, hc⟩ := (projected_deck ρ).mp (show ρ.val.hom d ∈ ρ.val.hom.range from ⟨d, rfl⟩)
    change π₀ (α • z) = π₀ (q₀ β • z)
    rw [hd, ← hc, mul_smul]
    exact (WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul Δ₀ c _).symm

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
