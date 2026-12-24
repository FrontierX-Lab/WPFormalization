import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingSignedEnds

/-! Transfer a labelled stock basis to an actual lifted chamber. -/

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

open WP.V5.Local.BorderedWP.TraceCoordinates WP.V5.Spectral.Classical

local notation "Γ" => S.Source.val
variable {K : NeckCut S r w} {D : MulticurveCutData S.n r} {i : Fin S.n}

structure Planted (K : NeckCut S r w) where
  v : Vertex Γ K.axis
  B : FreeGroup Bool ≃* CutTree.componentStabilizer Γ K.axis v
  first : pslConjugateOrInverse K.a (B (of true)).val
  second : pslConjugateOrInverse K.b (B (of false)).val
  third : pslConjugateOrInverse (K.b * K.a) (B (of false * of true)).val

theorem signs_map {G : SurfaceGroup} {x y : Deck G} {H : Subgroup (Deck Γ)}
    (U : Deck G ≃* H) (h : pslConjugateOrInverse x y) :
    pslConjugateOrInverse (U x).val (U y).val := by
  obtain ⟨d,hd|hd⟩ := h
  · exact ⟨(U d).val,Or.inl (by rw [hd,map_mul,map_mul,map_inv]; rfl)⟩
  exact ⟨(U d).val,Or.inr (by rw [hd,map_mul,map_mul,map_inv,map_inv]; rfl)⟩

theorem Three.planted (T : Three K D i) (M : Frame)
    {v : Vertex Γ K.axis}
    (U : Deck model.Source.val ≃* CutTree.componentStabilizer Γ K.axis v)
    (h : ∀ t, pslConjugateOrInverse (meridian K D i t)
      (U (model.P.generator (T.order M t))).val) : Nonempty (Planted K) := by
  have eq := @pslConjugateOrInverse_equivalence Γ
  have h1 := h T.x
  have h2 := h T.y
  have h3 := h T.z
  rw [T.order_x] at h1
  rw [T.order_y] at h2
  rw [T.order_z] at h3
  exact ⟨⟨v,M.B.trans U,
    eq.trans T.first (eq.trans h1 (signs_map (S := S) U M.first)),
    eq.trans T.second (eq.trans h2 (signs_map (S := S) U M.second)),
    eq.trans T.third (eq.trans h3 (signs_map (S := S) U M.third))⟩⟩

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
