import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalNegative

/-! The oriented branch of a marked primitive is independent of the lift and the frame. -/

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

local notation "q" => QuotientGroup.mk' (Subgroup.center (SL(2, ℝ)))

def flagAt (a b : Deck R.val) (d : PSL2) :=
  flag (d * ρ.val.hom a * d⁻¹) (d * ρ.val.hom b * d⁻¹)

theorem flag_lift (a b : Deck R.val) (U : SL(2, ℝ)) :
    flagAt ρ a b (q U) =
      directed (U * (δ a).val * U⁻¹) (U * (δ b).val * U⁻¹) := by
  have he (d : Deck R.val) : q (δ d).val = ρ.val.hom d := by
    change (QuotientGroup.mk (δ d).val : PSL2) = ρ.val.hom d
    rw [l.projects]
    exact congrArg Subtype.val (l.equivalence.apply_symm_apply (ρ.val.hom.rangeRestrict d))
  simp only [flagAt,← he,← map_inv,← map_mul,flag_proj]

theorem flag_at_one (a b : Deck R.val) :
    flagAt ρ a b 1 = flag (ρ.val.hom a) (ρ.val.hom b) := by simp [flagAt]

theorem flag_cases (hne : A ≠ B) (hA : Runs o ho A (δ a)) (hB : Runs o ho B (δ b)) :
    (Negative o ho B (δ b) ∧ ∀ d : PSL2, 0 < flagAt ρ a b d) ∨
    (¬Negative o ho B (δ b) ∧ ∀ d : PSL2, flagAt ρ a b d < 0) := by
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  rw [(QuotientGroup.mk'_surjective _).forall,(QuotientGroup.mk'_surjective _).forall]
  simp only [flag_lift ρ l]
  exact directed_cases hG o ho A (coreDomain_closed _) (coreDomain_convex _)
    (actual_boundary ρ) hne hA hB

theorem negative_iff (hne : A ≠ B) (hA : Runs o ho A (δ a)) (hB : Runs o ho B (δ b)) :
    Negative o ho B (δ b) ↔ 0 < flag (ρ.val.hom a) (ρ.val.hom b) := by
  rw [← flag_at_one]
  rcases flag_cases ρ l o ho hne hA hB with h|h
  · exact iff_of_true h.1 (h.2 1)
  exact iff_of_false h.1 (h.2 1).not_gt

include hL in
theorem flag_global (ha : labelled P a) (hb : labelled P b) (hn : apart a b) :
    (∀ d : PSL2, 0 < flagAt ρ a b d) ∨ (∀ d : PSL2, flagAt ρ a b d < 0) := by
  let l := classicalLift (Deck Γ) (Γ).property.2
  obtain ⟨z,hz⟩ := ρ.property.core_interior_nonempty
  obtain ⟨J,hJ⟩ := runs_label ρ l hL z hz ha
  obtain ⟨K,hK⟩ := runs_label ρ l hL z hz hb
  exact (flag_cases ρ l z hz ((runs_apart ρ l z hz hJ hK).mpr hn) hJ hK).imp And.right And.right

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
