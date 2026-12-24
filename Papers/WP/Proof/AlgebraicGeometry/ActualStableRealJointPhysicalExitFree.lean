import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalExitNoncommute

/-! Labelled pants on the reference surface, including when both ends are cusps. -/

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


open WP.V5.Local.BorderedWP

theorem Ends.fixed {i j : Fin S.n} (h : Ends S i j w) {u : S.G} {y : S.X}
    (hu : u ∈ MulAction.stabilizer S.G w) (hy : u • y = y) : u = 1 := by
  obtain ⟨ρ,rfl⟩ := Quot.exists_rep y
  let U := h.realized.some
  have hw := MulAction.mem_stabilizer_iff.mp hu
  rw [← U.names] at hw
  obtain ⟨φ,rfl,ha,hb⟩ := lift_pair S.M hw
  have hf : S.act.action.smul (mappingClassOf S.P S.M φ) (toMarkedClass ρ) =
      toMarkedClass ρ := hy
  rw [S.act.on_representatives] at hf
  obtain ⟨v,hv⟩ := conjugate_of_eq ρ hf.symm
  change ∀ d, ρ.val.hom (φ.val.symm d) = v⁻¹ * ρ.val.hom d * v at hv
  have hh (d : Deck Γ) (hd : φ.val d = d) :
      v * ρ.val.hom d = ρ.val.hom d * v := by
    have he := hv d
    rw [φ.val.symm_apply_eq.mpr hd.symm, mul_assoc] at he
    exact eq_inv_mul_iff_mul_eq.mp he
  have he := no_common_center ρ (h.noncommuting U) (hh U.a ha) (hh U.b hb)
  rw [he] at hv
  have ht : φ = 1 := by
    apply Subtype.ext
    apply MulEquiv.ext
    intro d
    have ht := hv (φ.val d)
    rw [MulEquiv.symm_apply_apply, inv_one, one_mul, mul_one] at ht
    exact ρ.property.faithful ht.symm
  rw [ht,map_one]

theorem Ends.free {i j : Fin S.n} (h : Ends S i j w) :
    FreeOn (S := S) (MulAction.stabilizer S.G w) := by
  intro y u v e
  apply Subtype.ext
  apply inv_mul_eq_one.mp
  let H := MulAction.stabilizer S.G w
  exact h.fixed (H.mul_mem (H.inv_mem u.property) v.property)
    (y := y) (by rw [mul_smul,← show u.val • y = v.val • y from e,inv_smul_smul])

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
