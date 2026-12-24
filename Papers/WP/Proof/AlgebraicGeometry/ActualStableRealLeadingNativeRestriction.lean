import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingRestrictedProduct

/-! Geometric restriction onto the product of the actual fixed child marking groups. -/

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
variable {S : Fixed} {w : S.Words} (l : SL2Lift (Deck S.Source.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {r : ℕ}
  (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ i, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
    (Classes.representative l.group (κ i)).axis) (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤) (i₀ : Fin r)

local notation "Γ" => S.Source.val
local notation "a" => nativeReferencePSLAxis Γ l ∘ κ
local notation "hsimple" => nativeReferencePSLAxes_simple Γ l κ hs hd
local notation "β" => peripheralCuspClassEquiv Γ l S.P
local notation "Q" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
local notation "z" c:max => FiniteCut.GlobalFactory.lift l.group F
  ((componentEquiv l.group κ hi hs hd hf β).symm c)
local notation "G" c:max => cutSurface Γ l F (z c)
local notation "m" c:max => orderedNativeMixedLift S.Source l κ hi hs hd hf β c
local notation "I" c:max => originalNativeRegluingStabilizer S.Source l S.P κ hi hs hd hf c
local notation "V" c:max => originalNativeRegluingChamber S.Source l S.P κ hi hs hd hf c
local notation "Ω" c:max => FiniteCut.pieceGroup l.group F (z c)
local notation "hSub" c:max => original_finite_cut_deck_inclusion S.Source l F (z c) (G c) (m c) rfl
local notation "embed" M:max c:max => markedChamberDeckEmbedding (M c) (hSub c)

include i₀ in
theorem native_restriction (Y : Fin (Q).components → Fixed)
    (idx : ∀ c, Fin ((Q).boundaryCount c) ≃ Fin (Y c).n)
    (hg : ∀ c, (Q).genus c = (Y c).g)
    (M : ∀ c, ChildMarking S.Source l κ hi hs hd hf S.P c (Y c) (idx c))
    (c : Fin (Q).components) (ht : (Y c).g = 0) (hn : (Y c).n = 3)
    (hb : ∃ u v, label ((embed M c) u) ((embed M c) v) = w) :
    ∃ U : Restricted S w a Y, ∀ j, U.embed j = embed M j := by
  have hEmbed := child_embedding S.Source l S.P κ hi hs hd hf Y idx M
  have hWords := child_cuffs S.Source l S.P κ hi hs hd hf Y idx M
  let J := ((M c).equivalence.trans (m c).equivalence.symm).trans (I c)
  have hJ (x : Deck (Y c).Source.val) (y : ℍ) :
      (M c).plane ((x : PSL2) • y) = ((J x).val : PSL2) • (M c).plane y := by
    rw [show (J x).val = _ from hEmbed c x]
    exact (M c).equivariant x y
  have hB : ∃ u v, label (J u).val (J v).val = w := by
    obtain ⟨u,v,h⟩ := hb
    exact ⟨u,v,by rw [show (J u).val = _ from hEmbed c u,
      show (J v).val = _ from hEmbed c v,h]⟩
  obtain ⟨C⟩ := trivalent (S := S) hsimple i₀ (V c) (Y c) ht hn J (M c).plane (M c).oriented
    hJ (hWords c) hB
  obtain ⟨φ,hφ,hN,hK,hA⟩ := child_product S.Source l S.P S.M κ hi hs hd hf i₀ Y idx hg M
  exact ⟨⟨C,fun j => embed M j,φ,hφ,hN,hK,hA⟩,fun _ => rfl⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
