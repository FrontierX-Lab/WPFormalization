import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckShortFamily
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortSingle
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPairMoment

/-! The short physical value is independent of the orientations of the chosen peripheral words. -/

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


theorem brief_same_length (i j : Fin (n + 1)) (a b x y : β)
    (ha : pslConjugateOrInverse ((P₁).generator i) a)
    (hb : pslConjugateOrInverse ((P₁).generator j) b)
    (hx : pslConjugateOrInverse ((P₁).generator i) x)
    (hy : pslConjugateOrInverse ((P₁).generator j) y)
    (hl : Brief h ρ (b * a)) (hm : Brief h ρ (y * x)) :
    physicalLength (ρ.val.hom (y * x)) = physicalLength (ρ.val.hom (b * a)) := by
  have hs (u v : β) (hu : IsConj a u)
      (hv : pslConjugateOrInverse ((P₁).generator j) v)
      (hw : Brief h ρ (v * u)) :
      physicalLength (ρ.val.hom (v * u)) = physicalLength (ρ.val.hom (b * a)) := by
    obtain ⟨t,ht,hv'⟩ := label_eq.mp (same_label h ρ i j a b u v ha hu hb hv hl hw)
    rw [show v * u = t * (b * a) * t⁻¹ by rw [ht,hv']; group]
    rw [map_mul,map_mul,map_inv,physicalLength_conjugate]
  have eq := @pslConjugateOrInverse_equivalence (actualWPReference g (n + 1) h₁).val
  obtain ⟨t,ht|ht⟩ := eq.trans (eq.symm ha) hx
  · exact hs x y (isConj_iff.mpr ⟨t,ht.symm⟩) hy hm
  rw [← reverse_length h ρ x y]
  exact hs _ _ (isConj_iff.mpr ⟨t,by rw [ht]; group⟩)
    (labelled_inverse (S := (S₁)) hy) (brief_reverse h ρ _ _ hm)


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
