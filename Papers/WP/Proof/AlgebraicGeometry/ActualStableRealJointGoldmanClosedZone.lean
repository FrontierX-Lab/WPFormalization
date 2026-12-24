import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedStokes
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCarriedTotal
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCuffNamedSideGerm

/-! An open set meeting all deck orbits and intersecting only the named lift. -/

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

open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open scoped Pointwise

namespace Shore
open Metric Function
open Weighted

variable {Γ : SurfaceGroup} {a : PSLAxis Γ} (S : CutSides a)
    (ha : InjOn (WP.V5.Local.Representation.projection Γ ∘ a.axis) (Ico 0 a.period))


def zone (a : PSLAxis Γ) : Set ℍ := axisWall a ∪ cutComplement a

open Classical in
def side (x : ℍ) : CutComponent a :=
  if h : x ∈ cutComplement a then ConnectedComponents.mk (⟨x,h⟩ : CutPoint a) else S.left

theorem in_region {x : ℍ} (hx : x ∈ cutComplement a) :
    x ∈ componentRegion a (side S x) :=
  ⟨⟨x,hx⟩,by simp [side,hx],rfl⟩

theorem in_complement {x : ℍ} {C : CutComponent a} (h : x ∈ componentRegion a C) :
    x ∈ cutComplement a := by
  obtain ⟨x,_,rfl⟩ := h
  exact x.property

theorem side_eq {x : ℍ} {C : CutComponent a} (hx : x ∈ componentRegion a C) :
    side S x = C := by
  obtain ⟨x,hx,rfl⟩ := hx
  change ConnectedComponents.mk x = C at hx
  simpa only [side,dite_eq_left x.property] using hx

theorem region_open (C : CutComponent a) : IsOpen (componentRegion a C) := by
  rw [← actualSingleCutComponentEquiv_region]
  exact CutTree.componentRegion_isOpen _ _ _

theorem move_component_region (g : Deck Γ) (C : CutComponent a) :
    ∃ B, g • componentRegion a C = componentRegion a B := by
  let e := actualSingleCutComponentEquiv Γ a
  let E := CutTree.componentAction Γ (fun _ : Fin 1 => a) g (e C)
  refine ⟨e.symm E,?_⟩
  rw [← actualSingleCutComponentEquiv_region Γ a (e.symm E)]
  change (fun z : ℍ => (g : PSL2) • z) '' componentRegion a C =
    CutTree.componentRegion Γ (fun _ : Fin 1 => a) (e (e.symm E))
  rw [e.apply_symm_apply]
  exact ((CutTree.componentRegion_move Γ (fun _ : Fin 1 => a) g (e C)).trans
    (congrArg _ (actualSingleCutComponentEquiv_region Γ a C))).symm

theorem side_move (g : Deck Γ) {x : ℍ} (hx : x ∈ cutComplement a) :
    componentRegion a (side S ((g : PSL2) • x)) = g • componentRegion a (side S x) := by
  obtain ⟨B,hB⟩ := move_component_region g (side S x)
  have h : (g : PSL2) • x ∈ componentRegion a B := by
    rw [← hB]
    exact ⟨x,in_region S hx,rfl⟩
  rw [side_eq S h,hB]

include S ha in
theorem zone_open : IsOpen (zone a) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x (hx|hx)
  · obtain ⟨U,hU,hx',hu⟩ := actual_simple_cuff_named_side_germ S ha x hx
    refine mem_of_superset (hU.mem_nhds hx') ?_
    intro y hy
    rcases hu hy with (h|h)|h
    · exact Or.inl h
    · exact Or.inr (in_complement h)
    · exact Or.inr (in_complement h)
  exact mem_of_superset ((region_open _).mem_nhds (in_region S hx))
    fun _ hy => Or.inr (in_complement hy)

theorem zone_orbit (a : PSLAxis Γ) (x : ℍ) :
    ∃ g : Deck Γ, (g : PSL2) • x ∈ zone a := by
  by_cases hx : x ∈ translatedWalls a
  · obtain ⟨g,y,hy,rfl⟩ := mem_iUnion.mp hx
    exact ⟨g⁻¹,by rw [Subgroup.coe_inv,inv_smul_smul]; exact Or.inl hy⟩
  exact ⟨1,by rw [Subgroup.coe_one,one_smul]; exact Or.inr hx⟩

include S in
theorem zone_stabilizer (g : Deck Γ) {x : ℍ} (hx : x ∈ axisWall a)
    (hy : (g : PSL2) • x ∈ zone a) : ∃ i : ℤ, a.deck ^ i = g := by
  have hu : (g : PSL2) • x ∈ (fun z : ℍ => (g : PSL2) • z) '' axisWall a :=
    mem_image_of_mem _ hx
  have hv := hy.resolve_right fun h => h (mem_iUnion.mpr ⟨g,hu⟩)
  have he : g ∈ wallStabilizer a :=
    MulAction.mem_stabilizer_iff.mpr ((S.simpleLifts g).resolve_left fun h =>
      disjoint_left.mp h hv hu)
  rw [S.edgeCyclic] at he
  exact Subgroup.mem_zpowers_iff.mp he

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
