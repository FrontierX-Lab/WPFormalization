import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortWitness
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortAutomorphism

/-! A short labelled pair forces the stabilizer to be trivial. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit

open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicGaps.Normal OrderTrace
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.BorderedWP WP.V5.GenuineChildCut

local notation "M" => SL(2, ℝ)
variable {Γ : Subgroup SL(2, ℝ)} {a b d : Γ} {P A B : SL(2, ℝ)}


open ComplexEtale ComplexEtale.Forget

open WP.V5.Local.WPSource WP.V5.Local.WeilPetersson WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open Physical.Holonomy.Goldman.Periods.Filling Surface.Realizable
open WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicGaps.Normal.BasedPair
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₁" => Collision.stable_succ hr
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "D₁" => Deck (Subtype.val (R₁))
variable (ρ : BorderedWP.MarkedRepresentation
    (actualWPPeripheral g (n + 1) (Collision.stable_succ hr)) 0)
local notation "Δ" => linearGroup (markedImage ρ)
local notation "L" => Surface.Realizable.lift ρ


open _root_.AlgebraicGeometry CategoryTheory Physical Surface
open Leading Leading.Fixed Leading.Fixed.Trinion
open WP.Geometry.Cohomology WP.V5.Local.Statements
open scoped Manifold ContDiff
local notation "S₁" => Leading.Fixed.mk g (n + 1) h₁ 0 (fun _ => le_rfl)
local notation "c₁" => complexify (WP.dimension g (n + 1))


open Set MeasureTheory Physical.Surgery WP.V5.BoundaryRelabelProposal
open scoped ENNReal

local notation "π₀" => QuotientGroup.mk' (Subgroup.center SL(2, ℝ))

variable {N : GeometricMarkingGroup (actualWPPeripheral g (n + 1) (Collision.stable_succ hr))}

theorem short_free (i j : Fin (n + 1))
    (hs : pairMoment i j (toModuli ρ) < turnRadius ^ 2 / 2)
    (C : InversePrecompositionAction (P₁) 0 N) :
    Subsingleton (actualStabilizer (P₁) 0 C (toMarkedClass ρ)) := by
  obtain ⟨d,hd,hv⟩ := short_witness hr ρ i j hs
  let _ := N.inner_normal
  have he (s : actualStabilizer (P₁) 0 C (toMarkedClass ρ)) : s.val = 1 := by
    have ht : Function.Surjective (mappingClassOf (P₁) N) :=
      QuotientGroup.mk'_surjective N.inner
    obtain ⟨b,hb⟩ := ht s.val
    obtain ⟨A,hA⟩ := (stabilized_iff ρ C b).mp (hb.symm ▸ s.property)
    exact hb.symm.trans (short_inner hr ρ i j d hd hv b A hA)
  exact ⟨fun s t => Subtype.ext ((he s).trans (he t).symm)⟩

theorem short_aut (i j : Fin (n + 1))
    (hs : pairMoment i j (toModuli ρ) < turnRadius ^ 2 / 2)
    (Y : Physical.Object g (n + 1)) [Smooth Y.prestable.projection] (hy : UniformizedBy h₁ Y ρ) :
    Subsingleton (Y ⟶ Y) := by
  let C := actualBorderedInversePrecompositionAction (P₁) 0 (actualGeometricMarkingGroup (P₁))
  have := short_free hr ρ i j hs C
  obtain ⟨e,he⟩ := hy
  let E := (actualStabilizerEquiv h₁ ρ C).trans
    ((conjugateAut h₁ ρ e he).trans (pointedEquiv h₁ (Comparison.algebraic_maps h₁)).symm)
  exact E.surjective.subsingleton

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit
