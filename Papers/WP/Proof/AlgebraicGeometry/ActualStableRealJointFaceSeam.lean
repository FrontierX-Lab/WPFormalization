import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFacePanel

/-! Propagation of continuous chamber gauges across one ordered seam. -/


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

open WP.V5.Stage1.CoherentLift WP.V5.Local.WordMinimum GoldmanTwins
open Holonomy Holonomy.Goldman Holonomy.Goldman.Periods
local notation "T" => dualGraph Γ A
local notation "W" j:max => originalLiftedWall Γ A j 1



variable {X : Type*} [TopologicalSpace X] {L : X → Fin n → ℝ}
    (ρ : ∀ x, BorderedWP.MarkedRepresentation P (L x))

open WP.V5.Local.BasedCarrier WP.V5.Local.SupportConjugation
local notation "diag" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "pr" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)

theorem InGauges.change {v : V} {B C : X → PSL2} (h : InGauges E ρ v B)
    (hC : Continuous (fun x => (B x)⁻¹ * C x)) : InGauges E ρ v C := by
  intro b hb
  refine ((hC.inv.mul (h b hb)).mul hC).congr ?_
  intro x
  simp only [Pi.mul_apply,Pi.inv_apply]
  group

theorem gauge_criterion {v : V} (hv : ∃ U, InGauges E ρ v U)
    (a b : Deck Γ) (ha : a • v = v) (hb : b • v = v)
    (Q : ∀ x, Pair P (L x)) (hA : ∀ x, (Q x).a = a) (hB : ∀ x, (Q x).b = b)
    (C : X → PSL2) :
    InGauges E ρ v C ↔ Continuous (fun x => (C x)⁻¹ * gauge (Q x) (ρ x)) := by
  have hh (U : X → PSL2) (hu : InGauges E ρ v U) :
      Continuous (fun x => (U x)⁻¹ * gauge (Q x) (ρ x)) := by
    apply continuous_probe (hu a ha) (hu b hb)
    · intro x
      rw [← hB x]
      simpa only [inv_inv] using isAxial_conjugate (U x)⁻¹ _ ((Q x).second (ρ x))
    intro x
    rw [← hA x,← hB x]
    simpa only [inv_inv] using (gauge_unit (Q x) (ρ x)).conj (U x)⁻¹
  refine ⟨hh C,fun hc => ?_⟩
  obtain ⟨U,hu⟩ := hv
  refine hu.change E ρ (((hh U hu).mul hc.inv).congr ?_)
  intro x
  simp only [Pi.mul_apply,Pi.inv_apply]
  group

variable (F : ∀ x, BorderedWP.ClassicalFNCoordinates E (L x))

theorem seam {j : I} (p : Panel E j)
    (hc : ∀ v, ∃ U, InGauges E ρ v U)
    (ht : Continuous (fun x => axialDistance (p.first (F x)) (p.second (F x))
      (BorderedWP.toMarkedClass (ρ x)))) (C : X → PSL2) :
    InGauges E ρ p.left C ↔ InGauges E ρ p.right C := by
  have hL := gauge_criterion E ρ (hc p.left) _ _ p.fixedLeft (show
      (p.v * (A j).deck * p.v⁻¹) • p.left = _ from by
      rw [mul_smul,mul_smul,inv_smul_eq_iff.mpr p.hv.symm,p.fixedLeft,p.hv])
    (fun x => p.first (F x)) (fun _ => rfl) (fun _ => rfl) C
  have hR := gauge_criterion E ρ (hc p.right) _ _ p.fixedRight (show
      (p.w * (A j).deck * p.w⁻¹) • p.right = _ from by
      rw [mul_smul,mul_smul,inv_smul_eq_iff.mpr p.hw.symm,p.fixedRight,p.hw])
    (fun x => p.second (F x)) (fun _ => rfl) (fun _ => rfl) C
  let t (x : X) := axialDistance (p.first (F x)) (p.second (F x)) (BorderedWP.toMarkedClass (ρ x))
  have hd : Continuous (fun x => pr (diag (t x))) := QuotientGroup.continuous_mk.comp
    (WP.V5.Local.AnnularBorel.continuous_physical_diagonal.comp ht)
  rw [hL,hR]
  constructor
  · intro h
    refine (h.mul hd).congr ?_
    intro x
    rw [Pi.mul_apply,gauge_read _ _ _ (p.around (F x)).1.1,mul_assoc]
  intro h
  refine (h.mul hd.inv).congr ?_
  intro x
  rw [Pi.mul_apply,gauge_read _ _ _ (p.around (F x)).1.1]
  dsimp only [Pi.inv_apply,t]
  group

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face
