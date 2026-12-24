import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFaceSeam

/-! Propagate one gauge through the true lifted pants tree. -/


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


theorem translate (v : V) (C : X → PSL2) (d : Deck Γ) :
    InGauges E ρ (d • v) C ↔ InGauges E ρ v (fun x => (ρ x).val.hom d⁻¹ * C x) := by
  constructor
  · intro h
    simpa only [inv_smul_smul] using h.transport E ρ d⁻¹
  intro h
  simpa only [map_inv,← mul_assoc,mul_inv_cancel,one_mul] using h.transport E ρ d

variable (F : ∀ x, BorderedWP.ClassicalFNCoordinates E (L x))
    (p : ∀ j, Panel E j)
    (hc : ∀ v, ∃ U, InGauges E ρ v U)
    (ht : ∀ j, Continuous (fun x => axialDistance ((p j).first (F x)) ((p j).second (F x))
      (BorderedWP.toMarkedClass (ρ x))))

include hc ht

theorem tree_gauges (C : X → PSL2) (u v : V) : InGauges E ρ u C ↔ InGauges E ρ v C := by
  have hs : IsSimpleCut Γ A := ⟨E.simple,E.disjoint⟩
  have adj (a b : V) (he : (T).Adj a b) : InGauges E ρ a C ↔ InGauges E ρ b C := by
    obtain ⟨hne,W₀,ha,hb⟩ := he
    obtain ⟨i,d,hW⟩ := W₀.property
    have hr := (original_singleton_cut_collapse_shared_wall Γ A i hs hne W₀ ha hb i d hW).2 rfl
    obtain ⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := actual_fine_retained_wall_incidence_orbit Γ A i hs
      (p i).distinct (p i).near (p i).far ⟨hne,W₀,ha,hb⟩ hr.1
    · rw [translate,translate]
      exact seam E ρ F (p i) hc (ht i) _
    rw [translate,translate]
    exact (seam E ρ F (p i) hc (ht i) _).symm
  obtain ⟨w⟩ := native_dualGraph_connected Γ A hs u v
  induction w with
  | nil => rfl
  | cons h _ ih => exact (adj _ _ h).trans ih

theorem tree_words (i : I) :
    ∃ C : X → PSL2, ∀ d : Deck Γ,
      Continuous (fun x => (C x)⁻¹ * (ρ x).val.hom d * C x) := by
  let v := (p i).left
  obtain ⟨C,hC⟩ := hc v
  have hf : ((p i).v * (A i).deck * (p i).v⁻¹) • v = v := by
    unfold v
    rw [mul_smul,mul_smul,inv_smul_eq_iff.mpr (p i).hv.symm,(p i).fixedLeft,(p i).hv]
  have hU := gauge_criterion E ρ (hc v) _ _ (p i).fixedLeft hf
    (fun x => (p i).first (F x)) (fun _ => rfl) (fun _ => rfl)
  refine ⟨C,fun d => ?_⟩
  have hr := (tree_gauges E ρ F p hc ht C v (d • v)).mp hC
  have hd := (hU _).mp ((translate E ρ v C d).mp hr)
  refine (hd.mul ((hU C).mp hC).inv).congr ?_
  intro x
  simp only [Pi.mul_apply,Pi.inv_apply,map_inv]
  group

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face
