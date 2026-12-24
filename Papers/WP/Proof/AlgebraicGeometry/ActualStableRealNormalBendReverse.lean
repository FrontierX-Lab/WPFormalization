import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalFlip

/-! Interior gaps are paired by a fixed-point-free involution swapping the two lengths. -/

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

theorem flip_square {a b : Deck R.val} (hr : Rigid a b)
    (h : flipPair (BasedPair.label a b) = BasedPair.label a b) : ∃ d, d ^ 2 = a := by
  rw [flip_pair,eq_comm,label_eq] at h
  obtain ⟨d,ha,hb⟩ := h
  have hh (v : Deck R.val) :
      a⁻¹ * d ^ 2 * v * (a⁻¹ * d ^ 2)⁻¹ = a⁻¹ * (d * (d * v * d⁻¹) * d⁻¹) * a := by
    rw [pow_two]
    group
  have he : d * (b⁻¹ * a⁻¹) * d⁻¹ = (d * b * d⁻¹)⁻¹ * (d * a * d⁻¹)⁻¹ := by group
  have hk : a⁻¹ * d ^ 2 = 1 := by
    apply hr
    · rw [hh,← ha,← ha]
      group
    rw [hh,← hb,he,← hb,← ha]
    group
  exact ⟨d,(inv_mul_eq_one.mp hk).symm⟩

theorem flip_exists (e : D.Bend) : flipPair (D.bendCode e) ∈ range D.bendCode := by
  obtain ⟨a,b,h,hh⟩ := D.bend_inner e
  rw [← h,flip_pair]
  exact D.bend_mem (inner_reverse ρ l hL D.base D.interior hh)

def reverseBend (e : D.Bend) : D.Bend := (D.flip_exists e).choose

theorem reverse_code (e : D.Bend) :
    D.bendCode (D.reverseBend e) = flipPair (D.bendCode e) := (D.flip_exists e).choose_spec

theorem reverse_twice : Function.Involutive D.reverseBend := by
  intro e
  apply D.bendCode_injective
  rw [D.reverse_code,D.reverse_code,flip_twice _]

theorem reverse_lengths (e : D.Bend) : D.pair (D.reverseBend e) = (D.pair e).swap := by
  rw [← (D.bend_axis (D.reverseBend e)).2,D.reverse_code,flip_lengths,(D.bend_axis e).2]

theorem reverse_ne (e : D.Bend) : D.reverseBend e ≠ e := by
  intro he
  obtain ⟨a,b,h,ha,_⟩ := D.bend_inner e
  obtain ⟨d,hd⟩ := flip_square (D.bend_rigid e h.symm)
    (by rw [h,← D.reverse_code,he])
  have hh := (P.primitive i).2
  rcases (root_runs_iff ρ l D.base D.interior i (hL i)).mp (negative_runs _ _ _ ha) with rfl|rfl
  · exact hh d 2 le_rfl hd
  exact hh d⁻¹ 2 le_rfl (by rw [inv_pow,hd,inv_inv])
end MarkedGaps

end WP.Geometry.HyperbolicGaps.Normal
