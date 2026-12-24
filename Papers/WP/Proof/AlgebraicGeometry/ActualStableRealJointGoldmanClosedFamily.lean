import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedPoint

/-! Coherent primitives exist over every chamber of the singleton cut. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


open WP WP.External WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
  WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

open WP.V5.ActualCutFibre WP.V5.ReindexedCut WP.External.HyperbolicPacking
open FiniteCut.GlobalFactory WP.V5.Local.Statements WP.V5.Local.BorderedSource

open WP.V5.Stage1.FermiCollar
open scoped Pointwise
namespace Shore

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n : ℕ}
  (κ : Fin 1 → Classes.Primitive l.group) (hi : Function.Injective κ)
  (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : OrbitSurface.area l.group univ ≠ ⊤) (P₀ : PeripheralSystem R.val n)

local notation "β" => peripheralCuspClassEquiv R.val l P₀
local notation "D" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
set_option quotPrecheck false
local notation "v[" c "]" => (componentEquiv l.group κ hi hs hd hf β).symm c
local notation "z[" c "]" => GlobalFactory.lift l.group F (v[c])
local notation "Γ[" c "]" => cutSurface R.val l F (z[c])
local notation "m[" c "]" => orderedNativeMixedLift R l κ hi hs hd hf β c
local notation "hSub[" c "]" => original_finite_cut_deck_inclusion R l F (z[c]) (Γ[c]) (m[c]) rfl



local notation "Word" => Deck R.val

variable (f : Deck R.val → Deck R.val → ℝ)
  (hbar : ∀ a b c, barBoundary f a b c = 0)
include hbar in
theorem representative_primitive (c : Fin (D).components) :
    ∃ z, OnRegion f (cutComponent l.group F (z[c])) z := by
  have he : ∃ j, (D).edgeVertex j = c := by
    have h := (cut_connected l.group κ hi hs hd hf β).2
      ((D).edgeVertex (0,0)) (Finset.mem_univ _) c (Finset.mem_univ _)
    induction h with
    | refl => exact ⟨_,rfl⟩
    | @tail x y _ hxy _ =>
      obtain ⟨_,_,e,h | h⟩ := hxy
      · exact ⟨_,h.2⟩
      · exact ⟨_,h.2⟩
  have h₀ : 2 < 2 * (D).genus c + (D).boundaryCount c :=
    native_marked_vertex_stable l.group κ hi hs hd hf β c
  let T := actualWPReference _ _ h₀
  let Q := actualWPPeripheral _ _ h₀
  let A := actualWPPants _ _ h₀
  obtain ⟨M,_,_,_⟩ :=
    original_refined_cut_has_prescribed_marked_piece_of_reference R l κ hi hs hd hf β c T Q A
  obtain ⟨j,hj⟩ := he
  have hk : 0 < (D).boundaryCount c :=
    Fintype.card_pos_iff.mpr ⟨(Sum.inr ⟨j,hj⟩ : (D).Boundary c)⟩
  let E : Deck (Γ[c]) ≃* cutStabilizer R.val l F (z[c]) :=
    ((cutStabilizer R.val l F (z[c])).equivMapOfInjective (Deck R.val).subtype
      Subtype.val_injective).symm
  let H := E.trans (MulEquiv.subgroupCongr (cut_stabilizer R.val l F (z[c])))
  exact pointed_region f hbar Q hk _ (M.equivalence.trans H)

include hi hs hd hf P₀ hbar in
theorem singleton_primitive :
    ∃ Z, ∀ z ∈ cutOpen l.group {κ 0}, Regional f (cutComponent l.group {κ 0} z) Z := by
  have hF : F = {κ 0} := by ext x; simp [orderedCut]
  rw [← hF]
  let V (i : Fin (D).components) := cutComponent l.group F (z[i])
  obtain ⟨Z,hZ⟩ := region_family f hbar V
    (fun i j b hb => by
      by_contra h
      exact not_translated R.val l F (v[i]) (v[j])
        ((componentEquiv l.group κ hi hs hd hf β).symm.injective.ne h) b hb)
    (representative_primitive R l κ hi hs hd hf P₀ f hbar)
  refine ⟨Z,fun z hz => ?_⟩
  obtain ⟨w,d,he⟩ := covered_region (R := R) l F z hz
  refine hZ _ ((componentEquiv l.group κ hi hs hd hf β) w) d ?_
  unfold V
  rw [Equiv.symm_apply_apply]
  exact he

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
