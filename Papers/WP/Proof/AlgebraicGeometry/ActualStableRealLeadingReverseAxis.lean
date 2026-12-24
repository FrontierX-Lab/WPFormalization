import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingMatchedRecursion

/-! Reversing a primitive axis reverses the strict side of any normalization. -/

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

open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial

open FreeGroup (of)

open WP.V5.Local.BorderedWP.TraceCoordinates WP.V5.Spectral.Classical

local notation "Γ" => S.Source.val
variable {K : NeckCut S r w} {D : MulticurveCutData S.n r} {i : Fin S.n}

def reversed {G : SurfaceGroup} (u : PSLAxis G) : PSLAxis G where
  deck := u.deck⁻¹
  axis t := u.axis (-t)
  isometry := u.isometry.comp (show Isometry (fun t : ℝ => -t) from isometry_neg)
  period := u.period
  period_pos := u.period_pos
  translates t := by
    change (u.deck : PSL2)⁻¹ • u.axis (-t) = u.axis (-(t + u.period))
    rw [inv_smul_eq_iff,u.translates]
    congr 1
    ring
  primitive d m hm hd := u.primitive d⁻¹ m hm (by rw [inv_pow,hd,inv_inv])

theorem reversed_wall {G : SurfaceGroup} (u : PSLAxis G) :
    axisWall (reversed u) = axisWall u := by
  change range (fun t => u.axis (-t)) = range u.axis
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨-t,rfl⟩
  rintro ⟨t,rfl⟩
  exact ⟨-t,by simp⟩

theorem positive_side {G : SurfaceGroup} {u : PSLAxis G} (C : CutSides u)
    (z : ℍ) (hz : z ∈ FN.componentRegion u C.right) : 0 < (C.normalization⁻¹ • z).re := by
  obtain ⟨t,ht,rfl⟩ := C.rightSide hz
  rw [inv_smul_smul]
  exact ht

theorem opposite_right {G : SurfaceGroup} (u : PSLAxis G) (C : CutSides u)
    (E : CutSides (reversed u)) (z : ℍ) (hz : z ∈ FN.componentRegion u C.right) :
    z ∉ FN.componentRegion (reversed u) E.right := by
  intro he
  have hr : range (conjugateAxis C.normalization) = range (conjugateAxis E.normalization) := by
    rw [← show u.axis = conjugateAxis C.normalization from funext C.normalizedAxis,
      ← show (reversed u).axis = conjugateAxis E.normalization from funext E.normalizedAxis]
    exact (reversed_wall u).symm
  obtain ⟨hb,hc⟩ := same_axis_positive_diagonal _ _ hr z (positive_side C z hz)
    (positive_side E z he)
  let M := E.normalization⁻¹ * C.normalization
  have h (t : ℝ) : t + Real.log (M 0 0 ^ 2) = -t := by
    apply isometry_axis.injective
    rw [← smul_axis_of_offDiagonal_zero M hb hc]
    dsimp only [M]
    rw [mul_smul,← C.normalizedAxis,inv_smul_eq_iff,← E.normalizedAxis]
    change u.axis t = u.axis (- -t)
    rw [neg_neg]
  linarith [h 0,h 1]

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
