import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalBendCode

/-! A single set of oriented return words works simultaneously in every marked core. -/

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

theorem bendCode_eq (e : D.Bend) {a b : Deck R.val}
    (ha : Negative D.base D.interior W (δ a)) (hb : move hG (δ b) W = e.val.val.val)
    (ht : 0 < level a b (BorderedWP.toMarkedClass ρ)) :
    D.bendCode e = BasedPair.label a b := by
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  obtain ⟨u,v,h,h₁,h₂,h₃⟩ := (D.signed_bend e).choose_spec.1
  have hx := actual_period ρ l D.base D.interior i (hL i)
  have he := D.negative_eq (a := u) ⟨_,hx,h₁⟩ ha
  rw [← he,level_lift ρ l] at ht
  have hh := switch_unique hG D.base D.interior W hx (D.scheme.internal e).1 h₁ h₃
    (h₂.trans hb.symm) ht
  rw [he,(δ).injective hh] at h
  exact h.symm

theorem bend_mem {a b : Deck R.val} (h : Inner ρ l D.base D.interior (A := W) a b) :
    BasedPair.label a b ∈ range D.bendCode := by
  obtain ⟨ha,hb,ht,hs⟩ := h
  obtain ⟨e,d,h₁,h₂⟩ := D.present hb
  have he : e ∉ range (bundled hG D.base D.interior W D.scheme.R) := by
    rw [D.residual_test,← h₂]
    exact ⟨(move_incoming hG W _ _).mpr ⟨_,rfl⟩,mt (touch_pull ρ l hL D.base D.interior h₁) ht⟩
  have hne := awake.ne hG D.base D.interior W ⟨_,hb⟩
  have hr := runs_conj ρ l hL D.base D.interior
    (negative_label ρ l D.base D.interior ha) (negative_runs _ _ _ ha) b
  have ha' := negative_conj ρ l hL D.base D.interior hne.symm hr ha d
  rw [h₁] at ha'
  have hh : move hG (δ (d * b * d⁻¹)) W = e.val.val := by
    have hd : move hG (δ d)⁻¹ W = W := by
      simpa only [h₁] using move_inv hG (δ d) W
    rw [map_mul,map_mul,map_inv,move_mul,hd,move_mul,h₂]
  refine ⟨⟨e,he⟩,?_⟩
  rw [D.bendCode_eq ⟨e,he⟩ ha' hh (by rw [level_conj]; exact hs)]
  exact (label_eq.mpr ⟨d,rfl,rfl⟩).symm

variable {τ : BorderedWP.MarkedRepresentation P L}
    {m : SL2Lift (Deck (BorderedWP.markedImage τ))} (E : MarkedGaps τ m hL i)
    {g : ℕ} {J : ReferencePants R P g} (F : BorderedWP.ClassicalFNCoordinates J L)

include F in
theorem bend_transfer : range D.bendCode ⊆ range E.bendCode := by
  rintro _ ⟨e,rfl⟩
  obtain ⟨a,b,h,hh⟩ := D.bend_inner e
  rw [← h]
  exact E.bend_mem (inner_transfer ρ l hL i F D.base D.interior τ m E.base E.interior hh)

include F in
theorem bend_stable : range D.bendCode = range E.bendCode :=
  Set.Subset.antisymm (D.bend_transfer E F) (E.bend_transfer D F)
end MarkedGaps

end WP.Geometry.HyperbolicGaps.Normal
