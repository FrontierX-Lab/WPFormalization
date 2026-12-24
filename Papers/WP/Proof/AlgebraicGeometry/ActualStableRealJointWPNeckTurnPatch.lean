import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckReturn

/-! The physical circle leaves conformal disk changes equivariant on the old side. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric
open Forget Forget.Fibre Collision Clutch.Contract IsManifold
local notation "k₀" => Spec (CommRingCat.of ℂ)


open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Developing
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspEuclideanArea
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
local notation "SL₂" => SL(2, ℝ)

open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.CutTree
open WP.V5.Local.BasedCarrier
open WP.V5.ActualCutFibre WP.V5.ReindexedCut WP.External.HyperbolicPacking
open FiniteCut.GlobalFactory
open scoped Pointwise
open Physical Physical.Surgery
variable {g n : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
    {D : ReferencePants R P g} (F : ClassicalFNCoordinates D 0) (i : Fin (WP.dimension g n))
    (ρ σ : BorderedWP.MarkedRepresentation P 0)
local notation "Γ" => markedImage ρ
local notation "ψ" => markedReferenceDeckEquiv ρ
local notation "a₀" => D.axis i
local notation "s₀" => D.sides i
local notation "Word" => Deck R.val

theorem turn_patch {U : Set ℍ} (hu : IsPreconnected U) (hn : U.Nonempty)
    (ha : ∀ z ∈ U, ∀ d : Word, physicalLength (ρ.val.hom (a₀).deck) <
      dist (ρ.val.hom d • z) (ρ.val.hom (a₀).deck • ρ.val.hom d • z))
    (t : ℝ) (hw : toMarkedClass σ = waistTurn F i t (toMarkedClass ρ)) :
    ∃ k : PSL2, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun z : ℍ => k • z) ∧
      ∀ d : Word, ∀ z ∈ U, ρ.val.hom d • z ∈ U →
        σ.val.hom d = k * ρ.val.hom d * k⁻¹ := by
  obtain ⟨v,hv,_⟩ := F.physicalTwists ρ i (t * cuff D i (toMarkedClass ρ))
  have he : toMarkedClass v = toMarkedClass σ := by
    rw [hw]
    apply F.chart.injective
    apply Subtype.ext
    rw [waistTurn_chart,F.actualTwist _ _ _ _ hv]
    rfl
  obtain ⟨c,hc⟩ := WP.V5.Spectral.PantsConjugacyProof.conjugate_of_marked_class_eq v σ he
  obtain ⟨k,hk⟩ := returning_twist F i ρ v hu hn ha _ hv
  refine ⟨c⁻¹*k,?_,fun d z hz hd => ?_⟩
  · obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective (c⁻¹*k)
    rw [← hA]
    exact UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ A) (by simp)
  rw [hc,hk d z hz hd]
  group

theorem oldChart_word {m l : ℕ} {hr : 2 < 2 * m + l} {Y : StableMarkedCurveFamily k₀ m l}
    [Smooth Y.prestable.projection]
    {u : BorderedWP.MarkedRepresentation (actualWPPeripheral m l hr) 0}
    (he : UniformizedBy hr Y u) {z w : ℍ} (hw : oldChart hr he z = oldChart hr he w) :
    ∃ d : Deck (actualWPReference m l hr).val, u.val.hom d • z = w := by
  have hp := (oldPoint_isOpenEmbedding _).injective (he.choose.symm.injective hw)
  obtain ⟨d,hd⟩ := (OrbitSurface.projection_eq_iff _ z w).mp hp
  obtain ⟨a,rfl⟩ := (lift u).surjective d
  exact ⟨a,(lift_smul u a z).symm.trans hd⟩


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
