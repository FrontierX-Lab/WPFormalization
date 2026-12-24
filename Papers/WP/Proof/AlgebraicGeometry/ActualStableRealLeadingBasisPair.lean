import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingBasisRecursion

/-! Recover a two-letter free marking from a generating pair and a left inverse. -/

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

theorem basis_pair {G : Type} [Group G] (x y : G)
    (h : Subgroup.closure {y,x} = ⊤)
    (g : G →* FreeGroup Bool) (hx : g x = of true) (hy : g y = of false) :
    ∃ B : FreeGroup Bool ≃* G, B (of true) = x ∧ B (of false) = y := by
  let f : FreeGroup Bool →* G := FreeGroup.lift fun i => if i then x else y
  have hx' : f (of true) = x := by simp [f]
  have hy' : f (of false) = y := by simp [f]
  have hl : g.comp f = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    cases i <;> simp [f,hx,hy]
  have hr : f.range = ⊤ := by
    apply top_unique
    rw [← h,Subgroup.closure_le]
    rintro a (rfl|rfl)
    · exact ⟨of false,hy'⟩
    exact ⟨of true,hx'⟩
  exact ⟨MulEquiv.ofBijective f
    ⟨(show LeftInverse g f from DFunLike.congr_fun hl).injective,f.range_eq_top.mp hr⟩,hx',hy'⟩

theorem meridian_basis {R : CofiniteSurfaceGroup}
    (E : FundamentalGroup PantsInterior pantsInteriorBasepoint ≃* Deck R.val)
    {x : Deck R.val}
    (hx : x = E pantsInteriorRightMeridian ∨ x = (E pantsInteriorRightMeridian)⁻¹) :
    ∃ B : FreeGroup Bool ≃* Deck R.val, B (of true) = x ∧
      B (of false) = E pantsInteriorLeftMeridian := by
  have hg : Subgroup.closure {E pantsInteriorLeftMeridian,x} = ⊤ := by
    apply top_unique
    rw [← (reference_meridians_generate_noncommute E).1,Subgroup.closure_le]
    rintro a (rfl|rfl)
    · exact Subgroup.subset_closure (by simp)
    rcases hx with rfl|rfl
    · exact Subgroup.subset_closure (by simp)
    exact inv_inv (E pantsInteriorRightMeridian) ▸
      (Subgroup.closure _).inv_mem (Subgroup.subset_closure (by simp))
  rcases hx with rfl|rfl
  · obtain ⟨g,ha,hb⟩ := exists_pantsInterior_hom_on_meridians (of false) (of true)
    exact basis_pair _ _ hg (g.comp E.symm.toMonoidHom) (by simp [hb]) (by simp [ha])
  obtain ⟨g,ha,hb⟩ := exists_pantsInterior_hom_on_meridians (of false) (of true)⁻¹
  exact basis_pair _ _ hg (g.comp E.symm.toMonoidHom) (by simp [hb]) (by simp [ha])

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
