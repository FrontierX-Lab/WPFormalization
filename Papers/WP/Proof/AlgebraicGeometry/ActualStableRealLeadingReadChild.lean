import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingNativeRestriction

/-! Recover the zero-turn equivariance from literal restrictions of the actual holonomy. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable


open WP.Geometry.HyperbolicGaps.Normal.BasedPair
variable {S : Fixed} {r d : ℕ} {w : S.Words} {a : Fin r → PSLAxis S.Source.val}


variable {Y : Fin d → Fixed} {m : ℕ}

open MeasureTheory
variable {E : Type} [MeasurableSpace E] {μ : Measure E}
variable {V : LengthView μ r} {pr : ℝ × ℝ → E} {A : Adapted S V w pr}

local notation "H" => MulAction.stabilizer S.G w
local notation "T" => referenceOrderedOrientedStabilizer S.M a

namespace Restricted

variable (F : Restricted S w a Y) (K : NeckCut S r w) (ha : K.axis = a)
    (R : Residual Y m) (x : PositiveLengths r) (B : Parts A.D R.kids)

def Compatible (F : Restricted S w a Y) (R : Residual Y m) (A : Adapted S V w pr)
    (x : PositiveLengths r) (B : Parts A.D R.kids) : Prop :=
  ∀ ρ : S.Reps, (A.read (BorderedWP.toMarkedClass ρ)).1 = x →
    ∃ τ : ∀ i, (R.kids i).Reps,
      (∀ i, (τ i).val = restrictMarkedHolonomy (F.embed (R.pick i)) ρ.val) ∧
      (A.read (BorderedWP.toMarkedClass ρ)).2.2 =
        B.assemble (fun i => BorderedWP.toMarkedClass (τ i))

theorem read_child (h : F.Compatible R A x B) (u : H) (z : labels R.kids) :
    (A.read (u • A.sewn x B (0,z))).2.2 = B.assemble (F.project K ha R u • z) := by
  let _ := S.M.inner_normal
  obtain ⟨f,hf⟩ : ∃ f, mappingClassOf S.P S.M f = u.val :=
    QuotientGroup.mk'_surjective S.M.inner _
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep (A.sewn x B (0,z))
  have h0 : BorderedWP.toMarkedClass ρ = A.sewn x B (0,z) := hρ
  let σ : S.Reps := ⟨BorderedWP.precompose S.P _ f ρ,S.act.admissible f ρ⟩
  have h1 : BorderedWP.toMarkedClass σ = u • A.sewn x B (0,z) := by
    change _ = u.val • A.sewn x B (0,z)
    rw [← h0,← hf]
    exact (S.act.on_representatives f ρ).symm
  obtain ⟨t,ht,ht'⟩ := h ρ (by rw [h0,A.read_sewn])
  obtain ⟨v,hv,hv'⟩ := h σ (by rw [h1,A.lengths_fixed,A.read_sewn])
  rw [h0,A.read_sewn] at ht'
  have hz : z = fun i => BorderedWP.toMarkedClass (t i) := B.assemble_injective ht'
  rw [h1] at hv'
  rw [hv']
  apply congrArg B.assemble
  rw [hz]
  funext i
  exact F.equivariant (K.carrier ha F.chamber u) f (hf.trans
    (K.carrier_val ha F.chamber u).symm) (R.pick i) ρ.val (t i) (v i) (ht i) (hv i)

def restriction (h : F.Compatible R A x B) (C : A.Rim) (hC : C.axis = a)
    (K : NeckCut S r w) (ha : K.axis = a) : C.Restriction x B where
  restrict := F.project K ha R
  onto := F.surjective K ha R
  exactness := F.exactness K ha R C hC
  child := F.read_child K ha R x B h

end Restricted

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
