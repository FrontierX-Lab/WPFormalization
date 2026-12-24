import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingSchedules

/-! Every realized complementary type is stable, independently of any coordinate comparison. -/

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


namespace Trinion

open FreeGroup (of)

local notation "Γ" => S.Source.val
variable {K : NeckCut S r w}

open WP.V5.Local.BasedCarrier
variable {w' : S.Words} {K' : NeckCut S r w'}

open WP.Geometry.HyperbolicGaps.Normal OrderTrace
open WP.V5.Local.Statements

variable (hS : ∀ i, 0 < S.L i) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (σ : S.Reps)
local notation "D" => census hS hd i σ

variable {L : List ℝ} (B : BoundaryList S i L)

theorem exit_labels (e : (D).Edge) (K : NeckCut S 1 ((D).edgeCode e))
    (j : Other L) (h : (D).destination e = (B.get j).val) :
    ∃ U : Enumeration K.extend.D 1,
      Schedule S i K.extend.D (exterior S.g j.val L ∘ LengthView.one.read) U := by
  have hh := edge_contacts hS hd i σ e K
  apply Star.exit_schedule B (K.star hh) hh.count.1 j
  intro t
  rw [hh.old_iff,h]
  constructor
  · rintro ⟨d,hd'⟩
    split at hd'
    · exact Or.inl hd'.symm
    exact Or.inr hd'.symm
  rintro (rfl|rfl)
  · exact ⟨0,rfl⟩
  exact ⟨1,rfl⟩

theorem return_labels (e : (D).Bend) (K : NeckCut S 2 ((D).bendCode e)) :
    ∃ m, ∃ U : Enumeration K.extend.D m, Schedule S i K.extend.D
      (kindData S.g L (cutKind hS hd i σ B e K) ∘ LengthView.two.read) U := by
  have hh := bend_contacts hS hd i σ e K
  apply Star.return_schedule B (K.star hh) hh.count.1
  intro t
  rw [hh.old_iff]
  simp [eq_comm]

theorem realized_stable (e : (D).Bend) (K : NeckCut S 2 ((D).bendCode e)) :
    ¬ vacant (kindData S.g L (cutKind hS hd i σ B e K)) := by
  obtain ⟨m,U,hU⟩ := return_labels hS hd i σ B e K
  intro h
  let x := positiveOnes 2
  have he := hU.lengths K.legal x
  rw [comp_apply] at he
  obtain ⟨a,ha,hb⟩ := h (LengthView.two.read x)
  rw [he,labelsOf] at ha
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
  apply hb
  simp only [List.length_ofFn]
  exact ((U.residual K.legal S.L S.hp x).kids j).hs

theorem type_independent (e : (D).Bend) (K U : NeckCut S 2 ((D).bendCode e)) :
    cutKind hS hd i σ B e K = cutKind hS hd i σ B e U :=
  (return_iff hS hd i σ B e e K U).mpr ⟨1,one_smul _ _⟩

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
