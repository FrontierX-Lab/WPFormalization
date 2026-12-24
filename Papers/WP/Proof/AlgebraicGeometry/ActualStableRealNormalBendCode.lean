import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalInner

/-! Signed return transporters record exactly the unsymmetrized pair of lengths. -/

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

local notation "Rep" => representatives hG D.base D.interior W (L i)

def SignedBend (e : D.Bend) (p : V) : Prop :=
  (∃ a b, BasedPair.label a b = p ∧
    same (matrix D.base D.interior W (δ a)) (diagonal (-(L i))) ∧
    move hG (δ b) W = e.val.val.val ∧
    same (matrix D.base D.interior W (δ b)) (D.scheme.B e)) ∧ lengths ρ p = D.pair e

theorem signed_bend (e : D.Bend) : ∃ p, D.SignedBend e p := by
  have hx := actual_period ρ l D.base D.interior i (hL i)
  obtain ⟨u, _, hu⟩ := shift_fix hG D.base D.interior W hx (-1)
  rw [Int.cast_neg, Int.cast_one, neg_one_mul] at hu
  obtain ⟨ha, g, he, hg⟩ := D.scheme.internal e
  refine ⟨BasedPair.label ((δ).symm u) ((δ).symm g), ⟨_, _, rfl, ?_⟩,
    adjacent_word ρ l hL _ _ _ ha.signs hg hu⟩
  rw [MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]
  exact ⟨hu,he,hg⟩

def bendCode (e : D.Bend) := (D.signed_bend e).choose

theorem bend_axis (e : D.Bend) : D.BendTrace e (D.bendCode e) := by
  obtain ⟨⟨a,b,h,h₁,h₂,_⟩,he⟩ := (D.signed_bend e).choose_spec
  have ha : Runs D.base D.interior W (δ a) :=
    ⟨_,actual_period ρ l D.base D.interior i (hL i),Or.inr h₁⟩
  exact ⟨⟨a,b,h,axis_runs ρ l _ _ ha,h₂⟩,he⟩

theorem bendCode_injective : Function.Injective D.bendCode := by
  intro e f hef
  obtain ⟨⟨a,b,h,h₁,h₂⟩,_⟩ := D.bend_axis e
  obtain ⟨⟨a',b',h',h₁',h₂'⟩,_⟩ := D.bend_axis f
  obtain ⟨d,ha,hb⟩ := label_eq.mp (h.trans (hef.trans h'.symm))
  have hd := wall_translate ρ l h₁ h₁' ha
  have hk : move hG (δ d)⁻¹ W = W := by
    simpa only [hd] using move_inv hG (δ d) W
  apply Subtype.ext
  refine D.normalize hd ?_
  rw [← h₂, ← h₂', hb, map_mul, map_mul, map_inv, move_mul, hk, move_mul]

theorem residual_test (r : Rep) :
    r ∉ range (bundled hG D.base D.interior W D.scheme.R) ↔
      incoming hG W r.val.val ∧ ¬Touch hG D.base D.interior W r.val.val := by
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  exact residual_iff hG D.base D.interior W (coreDomain_closed _) (coreDomain_convex _)
    (actual_boundary ρ) (actual_period ρ l D.base D.interior i (hL i))
    (fun j => ⟨_,D.label_period j⟩) _ D.scheme.incidences r

theorem bend_inner (e : D.Bend) :
    ∃ a b, BasedPair.label a b = D.bendCode e ∧ Inner ρ l D.base D.interior (A := W) a b := by
  obtain ⟨a,b,h,h₁,h₂,h₃⟩ := (D.signed_bend e).choose_spec.1
  refine ⟨a,b,h,⟨_,actual_period ρ l D.base D.interior i (hL i),h₁⟩,?_,?_,?_⟩
  · rw [h₂]
    exact e.val.val.property
  · rw [h₂]
    exact ((D.residual_test _).mp e.property).2
  rw [level_lift ρ l,turn_frame D.base D.interior W,turn_same h₁ h₃]
  exact turn_pos (D.scheme.internal e).1
end MarkedGaps

end WP.Geometry.HyperbolicGaps.Normal
