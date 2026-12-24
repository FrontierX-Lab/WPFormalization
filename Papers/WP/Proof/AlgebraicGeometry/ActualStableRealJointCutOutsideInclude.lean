import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutOutsideFinite
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckActiveFrame

/-! Embedding an arbitrary finite family of short primitive words as labelled cuffs. -/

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

open IsManifold Developing
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.WeilPetersson WP.Geometry.HyperbolicBoundary
open scoped Real
local notation "πi" => (Complex.ofReal Real.pi * Complex.I)
local notation "tw" => (2 * Complex.ofReal Real.pi * Complex.I)
local notation "SL₂" => SL(2, ℝ)

open Leading.Fixed.Trinion.Walk
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicThin Axial Axial.Classification
variable {n : ℕ} {R₀ : CofiniteSurfaceGroup} {P : PeripheralSystem R₀.val n}
  (ρ : BorderedWP.MarkedRepresentation P 0)
local notation "D₀" => Deck (Subtype.val R₀)
local notation "Y" => BorderedWP.markedImage ρ
local notation "M" => markedReferenceDeckEquiv ρ
local notation "Γ" => linearGroup (Y)


open WP.Geometry.HyperbolicMargulis Axial.PrimitiveRoots FreeLoops

open WP.V5.BoundaryRelabelProposal WP.V5.Stage1.MarkedPantsFamilyProposal
open BorderedWP.TraceCoordinates WP.V5.Local.MarkedReference
open WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
variable {g : ℕ}
local notation "X₀" => BorderedWP.MarkedRepresentation P 0


open WP.V5.Local.CoreMarking WP.V5.Local.ConformalWitness.ScreenedFiniteCap
namespace Outside

local notation "C₀" => BorderedWP.MarkedClass P 0
local notation "U₀" => BorderedWP.Moduli P 0
variable {i j : Fin n}


theorem include_words (D : ReferencePants R₀ P g) (x : C₀) {κ : Type} [Finite κ]
    (w : κ → D₀) (hd : ∀ t, IsAxial (w t : PSL2))
    (hp : ∀ t, ∀ c : D₀, ∀ k : ℕ, 2 ≤ k → c ^ k ≠ w t)
    (hl : ∀ t, distance x (project (w t)) < 1 / 2)
    (hi : Function.Injective (fun t => project (w t))) :
    ∃ (E : ReferencePants R₀ P g) (I : κ ↪ Fin (WP.dimension g n)),
      ∀ t, (E.axis (I t)).deck = w t := by
  obtain ⟨σ,rfl⟩ := Quot.exists_rep x
  let l := classicalLift (Deck R₀.val) R₀.val.property.2
  let _ := classicalLift_discrete (Deck R₀.val) R₀.val.property.2
  let _ := classicalLift_free (Deck R₀.val) R₀.val.property.2
  have ht (t) : 2 < |Matrix.trace (lift σ (w t)).val.val| := by
    apply (isAxial_mk_iff _).mp
    have hf : ((lift σ (w t)).val : PSL2) = σ.val.hom (w t) :=
      ((classicalLift (Deck (markedImage σ)) (markedImage σ).property.2).projects _).trans
        (lift_eval σ (w t))
    rw [hf]
    obtain ⟨a,ha,L,hL,h⟩ := hd t
    exact marked_reference_axis_is_axial σ l ⟨w t,a,ha,L,hL,h,hp t⟩
  let _ := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  obtain ⟨A,hA,hA'⟩ := short_family σ (w ∘ e.symm) (fun i => hd _)
    (fun i => hp _) (fun i => ht _) (fun i => hl _)
    (fun i j hij h => hij (e.symm.injective (hi (Quot.sound h))))
  have hh := actual_original_simple_cut_rank_le_pants_dimension l D A hA
  let J : Fin (Fintype.card κ) ↪ Fin (WP.dimension g n) := Fin.castLEEmb hh
  obtain ⟨E,hE,_⟩ := exists_actual_reference_pants_extending_simple_cut R₀ l P D A hA J
  refine ⟨E,e.toEmbedding.trans J,fun t => ?_⟩
  change (E.axis (J (e t))).deck = _
  exact (congrArg PSLAxis.deck (hE (e t))).trans
    ((hA' (e t)).trans (by simp only [Function.comp_apply,Equiv.symm_apply_apply]))

theorem project_match {a b : D₀} (h : project a = project b) : pslConjugateOrInverse a b :=
  @Quotient.exact (D₀) ⟨_,pslConjugateOrInverse_equivalence⟩ a b h

end Outside

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
