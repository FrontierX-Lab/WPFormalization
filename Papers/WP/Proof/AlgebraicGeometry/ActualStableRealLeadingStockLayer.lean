import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingStockResponse

/-! Descend the component response to all points of the given slice. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable

open WP.Geometry.HyperbolicGaps.Normal.BasedPair

open WP.V5.Local.CutNielsen WP.V5.Local.BasedCarrier WP.V5.Local.Statements
namespace Trinion.Stock

open BorderedWP (toMarkedClass)
open MeasureTheory
variable {S Z : Fixed}
local notation "X" => PositiveFNDomain S.g S.n
local notation "J" => Fin (pantsDimension S.g S.n)
local notation "Y" => PositiveFNDomain Z.g Z.n
local notation "I" => Fin (pantsDimension Z.g Z.n)
local notation "T" => actualWPPants Z.g Z.n Z.hs

variable {D : S.Decomposition} {slot : Fin (pantsDimension Z.g Z.n) →
    Fin (pantsDimension S.g S.n)} {f : Deck Z.Source.val →* Deck S.Source.val}
  (C : BorderedWP.ClassicalFNCoordinates D S.L)

theorem Response.layer (U : Response S Z D slot f) (s : Set X)
    (u : ∀ ρ : S.Reps, C.chart (toMarkedClass ρ) ∈ s → Z.Reps)
    (hu : ∀ ρ h, (u ρ h).val = restrictMarkedHolonomy f ρ.val) :
    ∃ A : Law S s Z.g Z.n slot, ∀ ρ h,
      A.chart ⟨C.chart (toMarkedClass ρ),h⟩ = Z.F.chart (toMarkedClass (u ρ h)) := by
  let T₀ := C.chart ⁻¹' s
  obtain ⟨y,hy,he⟩ := continuous_slice (S := S) (Z := Z) f T₀ u hu
  let a : s → T₀ := fun p => ⟨C.chart.symm p.val,by
    change C.chart (C.chart.symm p.val) ∈ s
    rw [C.chart.apply_symm_apply]
    exact p.property⟩
  have ha : Continuous a := (C.chart.symm.continuous.comp continuous_subtype_val).subtype_mk _
  let r : s → Y := Z.F.chart ∘ y ∘ a
  have hm : Measurable r :=
    (Z.F.chart.continuous.comp (hy.comp ha)).measurable
  have hr (p : s) (ρ : S.Reps) (h : C.chart (toMarkedClass ρ) = p.val) :
      r p = Z.F.chart (toMarkedClass (u ρ (by rw [h]; exact p.property))) := by
    have e : a p = ⟨toMarkedClass ρ,show C.chart (toMarkedClass ρ) ∈ s by
        rw [h]; exact p.property⟩ := Subtype.ext (C.chart.symm_apply_eq.mpr h.symm)
    simp only [r,comp_apply,e,he]
  have surj (p : s) : ∃ ρ : S.Reps, C.chart (toMarkedClass ρ) = p.val := by
    have hq : IsOpenQuotientMap (toMarkedClass : S.Reps → S.X) :=
      original_mixed_marked_projection_isOpenQuotientMap
    exact (C.chart.surjective.comp hq.surjective) p.val
  refine ⟨⟨r,hm,?_,?_⟩,fun ρ h => hr _ ρ rfl⟩
  · intro p j
    obtain ⟨ρ,hρ⟩ := surj p
    rw [hr p ρ hρ,Z.F.actualLength,hu,←hρ,C.actualLength,U.word]
    rfl
  · intro j
    obtain ⟨ε,hε,h⟩ := U.step j
    refine ⟨ε,hε,?_⟩
    intro p q i t hq
    obtain ⟨ρ,hρ⟩ := surj p
    obtain ⟨τ,hτ,_⟩ := C.physicalTwists ρ i t
    have ht : C.chart (toMarkedClass τ) = q.val := by
      rw [hq,←hρ]
      exact Subtype.ext (C.actualTwist ρ τ i t hτ)
    rw [hr p ρ hρ,hr q τ ht]
    exact h ρ τ _ _ (hu _ _) (hu _ _) i t hτ

end Trinion.Stock
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
