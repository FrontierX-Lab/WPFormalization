import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalBendInterior

/-! Choose a based orientation of prescribed signed waist words. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Local WP.V5.Local.CoreCover WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Stage1.FGCore WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicThin WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.CoreEndsDictionary WP.V5.Spectral.QuotientConjugacyProof

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (ρ : MarkedRepresentation P L)

local notation "Γ" => markedImage ρ
local notation "C" => coreDomain (Deck (Γ))
open WP.V5.Stage1.FermiCollar
open WP.V5.Local.CoreSL WP.V5.Local.WeilPetersson
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open scoped ENNReal

variable (l : SL2Lift (Deck (markedImage ρ)))
local notation "hG" => core_invariant (Deck (Γ)) l
open WP.Geometry.HyperbolicCollar
local notation "δ" => mixedFrickeNativeDeckEquiv ρ l
open WP.V5.Local.Statements
variable (hL : ∀ i, 0 < L i) (i : Fin n)
open WP.V5.GenuineChildCut

open BasedPair
namespace MarkedGaps
variable {ρ l hL i} (D : MarkedGaps ρ l hL i)
local notation "W" => cuffWall ρ i (hL i)
local notation "V" => Label (Deck R.val)


open OrderTrace


theorem based_negative {x : Deck R.val} (y : Deck R.val)
    (hx : pslConjugateOrInverse (P.generator i) x) :
    ∃ a b : Deck R.val, Negative D.base D.interior W (δ a) ∧
      pslConjugateOrInverse y b ∧ pslConjugateOrInverse (y * x) (b * a) := by
  obtain ⟨d,hd⟩ := hx
  let u := d⁻¹ * x * d
  let v := d⁻¹ * y * d
  have hu : Runs D.base D.interior W (δ u) := by
    apply (root_runs_iff ρ l D.base D.interior i (hL i)).mpr
    rcases hd with h|h
    · left
      unfold u
      rw [h]
      group
    right
    unfold u
    rw [h]
    group
  rcases negative_cases D.base D.interior W hu with h|h
  · exact ⟨u,v,h,⟨d⁻¹,Or.inl (by simp [v])⟩,
      ⟨d⁻¹,Or.inl (by unfold u v; group)⟩⟩
  refine ⟨u⁻¹,v⁻¹,by rw [map_inv]; exact h,⟨d⁻¹,Or.inr ?_⟩,⟨u * d⁻¹,Or.inr ?_⟩⟩
  · unfold v
    group
  unfold u v
  group

end MarkedGaps
end WP.Geometry.HyperbolicGaps.Normal
