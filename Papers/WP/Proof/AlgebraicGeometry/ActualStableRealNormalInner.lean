import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalTouchStable

/-! The same two original deck words realize an interior return in each core. -/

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

def Inner (a b : Deck R.val) : Prop :=
  Negative o ho A (δ a) ∧ active (event hG o ho A) (move hG (δ b) A) ∧
    ¬Touch hG o ho A (move hG (δ b) A) ∧ 0 < level a b (BorderedWP.toMarkedClass ρ)

variable (τ : BorderedWP.MarkedRepresentation P L)
  (m : SL2Lift (Deck (BorderedWP.markedImage τ))) (z : ℍ)
  (hz : z ∈ interior (coreDomain (Deck (BorderedWP.markedImage τ))))
local notation "ε" => mixedFrickeNativeDeckEquiv τ m
local notation "T" => coreDomain (Deck (BorderedWP.markedImage τ))
local notation "hT" => core_invariant (Deck (BorderedWP.markedImage τ)) m


include hL F in
theorem inner_transfer (h : Inner ρ l o ho (A := cuffWall ρ i (hL i)) a b) :
    Inner τ m z hz (A := cuffWall τ i (hL i)) a b := by
  obtain ⟨hA,hact,ht,hs⟩ := h
  have ha := negative_label ρ l o ho hA
  have hr := negative_runs o ho _ hA
  have hJ := (root_runs_iff τ m z hz i (hL i)).mpr ((root_runs_iff ρ l o ho i (hL i)).mp hr)
  have hB := runs_conj ρ l hL o ho ha hr b
  have hK := runs_conj τ m hL z hz ha hJ b
  have hn := awake.ne hG o ho (cuffWall ρ i (hL i)) ⟨_,hact⟩
  have hN := negative_conj ρ l hL o ho hn.symm hB hA b
  obtain ⟨h₁,_,h₂,_⟩ := transport ρ l hL F o ho τ m z hz hn hA hN hJ hK
  refine ⟨h₁,h₂.mp hact,?_,level_transfer ρ F hs τ⟩
  rw [touch_fixed τ m hL F z hz hJ hK (BorderedWP.toMarkedClass ρ)]
  exact mt (touch_fixed ρ l hL F o ho hr hB (BorderedWP.toMarkedClass ρ)).mpr ht

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
