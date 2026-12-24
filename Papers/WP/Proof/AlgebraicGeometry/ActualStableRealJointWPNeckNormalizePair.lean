import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckFiniteWords

/-! Positivity in every realization and exact normalization about the prescribed first cusp. -/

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
variable {g n : ℕ} (h : 2 < 2 * g + n)

local notation "h₁" => stable_succ h
local notation "P₀" => actualWPPeripheral g n h
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "β" => Deck (Subtype.val (actualWPReference g (n + 1) h₁))
local notation "β₀" => Deck (Subtype.val (actualWPReference g n h))
local notation "S₁" => (Leading.Fixed.mk g (n + 1) h₁ 0 (fun _ => le_rfl))
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
open Leading.Fixed.Trinion.Walk WP.V5.BoundaryRelabelProposal WP.V5.Local.BorderedSource

open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
open ShortExit Physical.Surgery Leading.Fixed.Trinion
variable (ρ : BorderedWP.MarkedRepresentation
    (actualWPPeripheral g (n + 1) (stable_succ h)) 0)

open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Local.BorderedWP.TraceCoordinates
local notation "SL₂" => SL(2, ℝ)
local notation "proj" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)
local notation "Raw" => BorderedWP.MarkedRepresentation (P₁) 0
local notation "r₁" => actualWPReference g (n + 1) h₁
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift

open Axial Axial.Classification WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.BasedCarrier WP.V5.Local.WeilPetersson

theorem pair_positive (i j : Fin (n + 1)) (hij : i ≠ j) (a b : β)
    (ha : pslConjugateOrInverse ((P₁).generator i) a)
    (hb : pslConjugateOrInverse ((P₁).generator j) b) :
    0 < physicalLength (ρ.val.hom (b * a)) := by
  obtain ⟨C,hC,B,hB⟩ := smooth_deletion h
  obtain ⟨σ,e⟩ := uniformizes h₁ B.source
  obtain ⟨τ,f⟩ := uniformizes h C
  obtain ⟨H,hc,hH⟩ := forget_lift h B e f
  have hx := Deletion.no_power h B e f H hc.continuous hH i j hij a b ha hb
  have hn : ρ.val.hom (b*a) ≠ 1 := by
    intro he
    have hz := ρ.property.faithful (he.trans (map_one ρ.val.hom).symm)
    exact hx i 1 0 (by simpa using hz)
  have hm : IsAxial (ρ.val.hom (b*a)) := by
    by_contra hh
    have hp := (parabolic_iff_not_axial_of_deck (markedImage ρ) _
      (show ρ.val.hom (b*a) ∈ ρ.val.hom.range from ⟨_,rfl⟩) hn).mpr hh
    obtain ⟨k,d,z,_,_,hd⟩ := (ρ.property.cusps (b*a)).mp hp
    exact hx k d z hd
  obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective (ρ.val.hom (b*a))
  rw [← hA] at hm ⊢
  exact translationLength_pos _ ((isAxial_mk_iff _).mp hm)

theorem normalize_pair (i j : Fin (n + 1)) (a b : β)
    (ha : pslConjugateOrInverse ((P₁).generator i) a)
    (hb : pslConjugateOrInverse ((P₁).generator j) b)
    (hu : Brief h ρ (b * a)) :
    ∃ d : β, pslConjugateOrInverse ((P₁).generator j) d ∧
      Brief h ρ (d * (P₁).generator i) := by
  rcases labelled_signed (S := (S₁)) ha with ha|ha
  · obtain ⟨d,hd,he,_⟩ := at_root h ρ i j _ _ ha hb hu
    exact ⟨d,hd,he⟩
  obtain ⟨d,hd,he,_⟩ := at_root h ρ i j _ _ ha
    (labelled_inverse (S := (S₁)) hb) (brief_reverse h ρ _ _ hu)
  exact ⟨d,hd,he⟩


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
