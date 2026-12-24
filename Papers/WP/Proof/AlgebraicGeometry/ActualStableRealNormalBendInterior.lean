import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalTouchReturn
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalBendReverse
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalBalancedReturn

/-! Both oriented words of a residual gap are genuine nonperipheral loops. -/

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

theorem unlabelled_first (e : D.Bend) {a b : Deck R.val}
    (h : BasedPair.label a b = D.bendCode e) : b ≠ 1 ∧ ¬ labelled P b := by
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  obtain ⟨a',b',he,_,hv,hb⟩ := (D.signed_bend e).choose_spec.1
  obtain ⟨c,_,hc⟩ := label_eq.mp (h.trans he.symm)
  have ht : active (event hG D.base D.interior W) (move hG (δ b') W) := by
    rw [hv]
    exact e.val.val.property
  have hn : W ≠ move hG (δ b') W := awake.ne hG D.base D.interior W ⟨_,ht⟩
  constructor
  · rintro rfl
    apply hn
    rw [hc]
    simp only [mul_one,mul_inv_cancel,map_one]
    apply Subtype.ext
    change _ = (fun z : ℍ => (1 : SL(2,ℝ)) • z) '' _
    simp
  intro hh
  have hl : labelled P b' := hc.symm ▸ labelled_conj hh c
  obtain ⟨j,hj⟩ := runs_label ρ l hL D.base D.interior hl
  have hne : W ≠ j := by
    intro h'
    rw [← h'] at hj
    exact hn (run_fix ρ l D.base D.interior hj).symm
  apply ((D.residual_test e.val).mp e.property).2
  rw [← hv]
  exact touch_of_return hG D.base D.interior W (coreDomain_closed _) (coreDomain_convex _)
    (actual_boundary ρ) (actual_period ρ l D.base D.interior i (hL i))
    (D.scheme.internal e).1 hb ht hne hj

theorem unlabelled_second (e : D.Bend) {a b : Deck R.val}
    (h : BasedPair.label a b = D.bendCode e) : b * a ≠ 1 ∧ ¬ labelled P (b * a) := by
  have ht : BasedPair.label a (b⁻¹ * a⁻¹) = D.bendCode (D.reverseBend e) := by
    rw [D.reverse_code, ← h, flip_pair]
  obtain ⟨hn,hp⟩ := D.unlabelled_first _ ht
  have he : b⁻¹ * a⁻¹ = a * (b * a)⁻¹ * a⁻¹ := by group
  rw [he] at hn hp
  refine ⟨fun h' => hn (by rw [h']; group),fun h' => hp (labelled_conj ?_ a)⟩
  obtain ⟨j,c,hj⟩ := h'
  refine ⟨j,c,?_⟩
  rcases hj with hj|hj
  · right
    rw [hj]
    group
  left
  rw [hj]
  group

end MarkedGaps
end WP.Geometry.HyperbolicGaps.Normal
