import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalShortPair
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalNotTouch

/-! A small equal-length realization supplies an actual interior marked return. -/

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

namespace Short

open OrderTrace WP.Geometry.HyperbolicModel.Axial.Classification

def waist : ℝ := 2 * Real.arcosh (11 / 10)

theorem waist_pos : 0 < waist := by
  have hn : 1 < (11 / 10 : ℝ) := by norm_num
  unfold waist
  exact mul_pos (by norm_num) (Real.arcosh_pos hn)

variable (o : ℍ) (ho : o ∈ interior (coreDomain (Deck (BorderedWP.markedImage ρ))))
    (A : BoundaryWall (coreDomain (Deck (BorderedWP.markedImage ρ))))

include hL in
theorem short_trace (b : Deck R.val) (hb : physicalLength (ρ.val.hom b) = waist) :
    |tau (matrix o ho A (δ b))| = 11 / 5 := by
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  have hn : b ≠ 1 := by
    rintro rfl
    have hp := waist_pos
    rw [← hb] at hp
    simp [physicalLength] at hp
  have he : (QuotientGroup.mk (δ b).val : PSL2) = ρ.val.hom b := by
    rw [l.projects]
    exact congrArg Subtype.val (l.equivalence.apply_symm_apply (ρ.val.hom.rangeRestrict b))
  have ht := trace_conjugate (δ b).val (wallFrame C o ho A)⁻¹
  rw [inv_inv] at ht
  have hh : traceLength (matrix o ho A (δ b)) = waist := by
    rw [← hb,axial_read _ he (actual_axial hL ρ b hn),traceLength,traceLength,matrix,ht]
  have hm := matrix_trace o ho A (δ b)
  rw [traceLength,Matrix.trace_fin_two,waist] at hh
  change 2 * Real.arcosh (|tau (matrix o ho A (δ b))| / 2) =
    2 * Real.arcosh (11 / 10) at hh
  rw [mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0)] at hh
  apply_fun Real.cosh at hh
  rw [Real.cosh_arcosh (by linarith),Real.cosh_arcosh (by norm_num)] at hh
  linarith

include hL in
theorem inner {a b : Deck R.val}
    (ha : Negative o ho A (δ a))
    (h₁ : physicalLength (ρ.val.hom b) = waist)
    (h₂ : physicalLength (ρ.val.hom (b * a)) = waist)
    (hb : ¬ labelled P b) (hc : ¬ labelled P (b * a)) :
    Inner ρ l o ho (A := A) a b := by
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  have h := short_trace ρ l hL o ho A b h₁
  have h' := short_trace ρ l hL o ho A _ h₂
  rw [map_mul] at h'
  obtain ⟨x,hx,hm⟩ := ha
  obtain ⟨ht,hu⟩ := short_pair hG o ho A (coreDomain_closed _) (coreDomain_convex _)
    (actual_boundary ρ) hx hm (h.trans h'.symm) (by rw [h]; norm_num)
  exact inner_of_active ρ l o ho ⟨x,hx,hm⟩ ht (by rw [level_lift ρ l]; exact hu) hb hc

end Short

end WP.Geometry.HyperbolicGaps.Normal
