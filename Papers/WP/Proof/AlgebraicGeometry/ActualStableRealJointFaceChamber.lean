import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFaceGauge
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFinePantsChamberRigidity
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ContinuousActualMarkedPants

/-! Reframe each true chamber in continuous trinion coordinates. -/


noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face

open WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource WP.V5.Local.Statements
open WP.V5.Local.CuspLabels WP.V5.Local.CoreMarking WP.V5.Local.MarkedReference
open WP.V5.CutComponentFamily WP.V5.GenuineChildCut WP.V5.ReindexedCut
open WP.V5.Spectral.ActualCuspCountProof WP.V5.ActualCutFibre WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory MarkedCut
open WP.Geometry.HyperbolicCusps
open BorderedWP.TraceCoordinates (actual_original_pants_representations_conjugate)

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  (E : ReferencePants R P g)

local notation "I" => Fin (pantsDimension g n)
local notation "Γ" => R.val
local notation "A" => E.axis
local notation "V" => Vertex Γ A


variable {X : Type*} [TopologicalSpace X] {L : X → Fin n → ℝ}
    (ρ : ∀ x, BorderedWP.MarkedRepresentation P (L x))

def InGauges (v : V) (C : X → PSL2) : Prop :=
  ∀ b : Deck Γ, b • v = v →
    Continuous (fun x => (C x)⁻¹ * (ρ x).val.hom b * C x)

theorem InGauges.transport {v : V} {C : X → PSL2} (h : InGauges E ρ v C) (d : Deck Γ) :
    InGauges E ρ (d • v) (fun x => (ρ x).val.hom d * C x) := by
  intro b hb
  have hfix : (d⁻¹ * b * d) • v = v := by rw [mul_assoc,mul_smul,mul_smul,hb,inv_smul_smul]
  refine (h (d⁻¹ * b * d) hfix).congr ?_
  intro x
  rw [map_mul,map_mul,map_inv]
  group

theorem chamber_of_model (v : V)
    (S : CofiniteSurfaceGroup) (Q : PeripheralSystem S.val 3) (pants : ReferencePants S Q 0)
    (e : Deck S.val ≃* CutTree.componentStabilizer Γ A v)
    (ell : X → Fin 3 → ℝ) (hc : Continuous ell)
    (h : ∀ x, BorderedWP.MixedAdmissible Q (ell x) (restrictMarkedHolonomy
      (Subgroup.subtype _ |>.comp e.toMonoidHom) (ρ x).val)) :
    ∃ C : X → PSL2, InGauges E ρ v C := by
  obtain ⟨τ,hτ⟩ := BorderedWP.TraceCoordinates.exists_continuous_actual_marked_pants S Q pants
  let t (x : X) := (⟨ell x,(h x).nonnegative⟩ : {y : Fin 3 → ℝ // ∀ j, 0 ≤ y j})
  have ht : Continuous t := hc.subtype_mk _
  let r (x) : BorderedWP.MarkedRepresentation Q (ell x) := ⟨_,h x⟩
  choose c hconj using (fun x => actual_original_pants_representations_conjugate S Q pants
    (ell x) (r x) (τ (t x)))
  refine ⟨c,fun b hb => ?_⟩
  let w := e.symm ⟨b,hb⟩
  refine ((continuous_representation_evaluation S w).comp (hτ.comp ht)).congr ?_
  intro x
  have h' := hconj x w
  change (τ (t x)).val.hom w = (c x)⁻¹ * (ρ x).val.hom (e (e.symm ⟨b,hb⟩)).val * c x at h'
  rw [e.apply_symm_apply] at h'
  exact h'

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face
