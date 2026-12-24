import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingStockLaw

/-! Pack the length-dependent offsets for all child charts into one parent chart. -/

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

open WP.V5.Local.CutNielsen WP.V5.Local.BasedCarrier WP.V5.Local.Statements
namespace Trinion.Stock

open MeasureTheory
variable {S : Fixed} {r : ℕ} {D : MulticurveCutData S.n r}
    (s : Fin (pantsDimension S.g S.n) ≃ Fin r ⊕ CutFNChildSlot D) (x : PositiveLengths r)
local notation "X" => PositiveFNDomain S.g S.n
local notation "J" => Fin (pantsDimension S.g S.n)
local notation "B" => cutFNPositiveCoordinates D s
local notation "F" => {p : X | ((B) p).1 = x}
local notation "b" c:max i:max => s.symm (.inr ⟨c,i⟩)

theorem adjust (A : ∀ c, Law S F (D.genus c) (D.boundaryCount c) (fun i => b c i)) :
    ∃ G : Offsets S, ∀ p : F, ∀ c, ((B) (G.apply p.val)).2.2 c = (A c).chart p := by
  have hs : MeasurableSet F := measurableSet_eq_fun
    (measurable_fst.comp (B).measurable) measurable_const
  have sat (p : X) (hp : p ∈ F) (q : X) (he : p.val.1 = q.val.1) : q ∈ F := by
    have h : ((B) q).1 = ((B) p).1 := by
      apply Subtype.ext
      exact funext fun j => congrFun he.symm (s.symm (.inl j))
    exact h.trans hp
  choose ε a hε ha h using fun c j => affine (A c) hs sat j
  let sign (i : J) : ℝ := Sum.elim (fun _ => 1) (fun u => ε u.1 u.2) (s i)
  let origin (l : J → ℝ) (i : J) := Sum.elim (fun _ => (0 : ℝ)) (fun u => a u.1 u.2 l) (s i)
  have hsign (i : J) : sign i = 1 ∨ sign i = -1 := by
    unfold sign
    rcases s i with j|⟨c,j⟩
    · exact Or.inl rfl
    exact hε c j
  have hm : Measurable origin := by
    apply measurable_pi_iff.mpr
    intro i
    simp only [origin]
    rcases s i with j|⟨c,j⟩
    · exact measurable_const
    exact ha c j
  let G : Offsets S := ⟨origin,hm,sign,hsign⟩
  refine ⟨G,fun p c => Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_))⟩
  · exact ((A c).length p i).symm
  · change origin p.val.val.1 (b c i) + sign (b c i) * p.val.val.2 (b c i) = _
    simp only [origin,sign,s.apply_symm_apply,Sum.elim_inr]
    exact (h c i p).symm

end Trinion.Stock
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
