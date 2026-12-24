import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalFlagLift

/-! The orientation of an inward shift is constant on the bordered FN chart. -/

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


open WP.V5.Local.FullWordCut

namespace OrderTrace

variable {g : ℕ} {D : ReferencePants R P g} (F : BorderedWP.ClassicalFNCoordinates D L)

variable (o : ℍ) (ho : o ∈ interior (coreDomain (Deck (BorderedWP.markedImage ρ))))

variable {a b c : Deck R.val}

variable {A B : BoundaryWall (coreDomain (Deck (BorderedWP.markedImage ρ)))}

include hL in
theorem flag_moved (ha : labelled P a) (hb : labelled P b) (hn : apart a b) (d : PSL2) :
    0 < flag (ρ.val.hom a) (ρ.val.hom b) ↔ 0 < flagAt ρ a b d := by
  rw [← flag_at_one]
  rcases flag_global ρ hL ha hb hn with h|h
  · exact iff_of_true (h 1) (h d)
  exact iff_of_false (h 1).not_gt (h d).not_gt

def facing (hL : ∀ i, 0 < L i) (ha : labelled P a) (hb : labelled P b)
    (hn : apart a b) : BorderedWP.MarkedClass P L → Prop :=
  Quot.lift (fun τ : BorderedWP.MarkedRepresentation P L =>
    0 < flag (τ.val.hom a) (τ.val.hom b)) (by
    rintro ρ τ ⟨u,h⟩
    rw [h,h]
    simpa only [flagAt,inv_inv] using propext (flag_moved ρ hL ha hb hn u⁻¹))

theorem facing_clopen (ha : labelled P a) (hb : labelled P b) (hn : apart a b) :
    IsClopen {x | facing hL ha hb hn x} := by
  let π : BorderedWP.MarkedRepresentation P L → BorderedWP.MarkedClass P L :=
    BorderedWP.toMarkedClass
  have hπ : Topology.IsQuotientMap π := isQuotientMap_quot_mk
  have he (d : Deck R.val) : Continuous (fun τ : BorderedWP.MarkedRepresentation P L =>
      τ.val.hom d) := by
    have h : Continuous (fun τ : Representation R => τ.hom d) :=
      (continuous_apply d).comp continuous_induced_dom
    exact h.comp continuous_subtype_val
  have hf : Continuous (fun τ : BorderedWP.MarkedRepresentation P L =>
      flag (τ.val.hom a) (τ.val.hom b)) := flag_cont.comp ((he a).prodMk (he b))
  refine ⟨hπ.isClosed_preimage.mp ?_,hπ.isOpen_preimage.mp (isOpen_lt continuous_const hf)⟩
  have hx : π ⁻¹' {x | facing hL ha hb hn x} = {τ | 0 ≤ flag (τ.val.hom a) (τ.val.hom b)} := by
    ext τ
    change 0 < flag (τ.val.hom a) (τ.val.hom b) ↔ 0 ≤ flag (τ.val.hom a) (τ.val.hom b)
    rw [← flag_at_one]
    rcases flag_global τ hL ha hb hn with h|h
    · exact iff_of_true (h 1) (h 1).le
    exact iff_of_false (h 1).not_gt (h 1).not_ge
  rw [hx]
  exact isClosed_le continuous_const hf

include F hL in
theorem flag_transfer (ha : labelled P a) (hb : labelled P b) (hn : apart a b)
    (h : 0 < flag (ρ.val.hom a) (ρ.val.hom b)) (τ : BorderedWP.MarkedRepresentation P L) :
    0 < flag (τ.val.hom a) (τ.val.hom b) := by
  have : PreconnectedSpace (BorderedWP.MarkedClass P L) := preconnected F
  have he := (facing_clopen hL ha hb hn).eq_univ ⟨BorderedWP.toMarkedClass ρ,h⟩
  change BorderedWP.toMarkedClass τ ∈ {x | facing hL ha hb hn x}
  rw [he]
  exact mem_univ _

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
