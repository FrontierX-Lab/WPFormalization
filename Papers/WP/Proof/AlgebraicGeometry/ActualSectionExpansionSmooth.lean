import Papers.WP.Proof.AlgebraicGeometry.ActualSectionExpansionMark

/-! The marked section of the expansion lies in the smooth locus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

namespace SectionExpansion

variable {S : Scheme.{0}} {g n : ℕ} (D : SectionExpansion S g n)
variable [IsLocallyNoetherian S] [S.IsSeparated]

attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.flat
  PointedPrestableFamily.lfp PointedPrestableFamily.connected
attribute [local instance] originalNoeth originalSeparated

theorem smooth_on_affine {R : CommRingCat.{0}} (v : Spec R ⟶ S) [IsOpenImmersion v]
    (x : Spec R) (hx : x.asIdeal.IsMaximal) : D.mark (v x) ∈ D.projection.smoothLocus := by
  let _ : LocallyOfFinitePresentation (actualIdealDualRelativeProj_toBase D.point.ker ≫
    D.F.projection) := D.lfp
  let y := v x
  let z := D.mark y
  have hz : D.projection z = y := by
    change (D.mark ≫ D.projection) y = y
    rw [D.mark_section]
    rfl
  have hc : D.down z = D.point y := congrArg (fun t : S ⟶ D.F.curve => t y)
    (D.contracts)
  obtain ⟨r, hr, hr'⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := D.projection) (g := v) z x hz
  have hrm : ((pullback.snd D.projection v) r).asIdeal.IsMaximal := hr' ▸ hx
  obtain ⟨O, hyO, ⟨eO⟩⟩ := D.line y
  have hSupp : D.down (pullback.fst D.projection v r) ∈ (D.point.ker.support : Set _) := by
    rw [hr, hc, Scheme.Hom.support_ker, D.point.isClosedEmbedding.isClosed_range.closure_eq]
    exact ⟨y, rfl⟩
  have ho : D.down (pullback.fst D.projection v r) ∈ O.val := by rwa [hr, hc]
  obtain ⟨U, hU, m, hm, t, ht, hOriginal, hType, hSub⟩ :=
    actualOriginalSection_closedFibreChart_subordinate D.F.projection D.point
      D.section_eq D.nodal v r hrm hSupp O.val ho
  let : m.IsMaximal := hm
  have hOriginal' : D.down z =
      D.point ((U.property.preimage D.point).fromSpec ⟨m, inferInstance⟩) := by
    exact (congrArg (fun u => D.down u) hr).symm.trans hOriginal
  have hy : (U.property.preimage D.point).fromSpec ⟨m, inferInstance⟩ = y :=
    D.point.isClosedEmbedding.injective (hOriginal'.symm.trans hc)
  rcases hType with hSmooth | hNode
  · exact actualOriginalSmoothProj_mem_smoothLocus D.F.projection D.point D.section_eq
      U hU m t hSmooth ht z hOriginal'
  · let e := actualClosedMarkLineRestrict D.point (show U ≤ O from hSub) eO
    have hMark := D.restrict U e
    have hResult := actualOriginalNodalCanonicalMark_mem_smoothLocus D.F.projection D.point
      D.section_eq U hU D.mark e hMark m t (Classical.choice hNode) ht
    rw [hy] at hResult
    exact hResult

def smooth : SmoothSectionNeighbourhood D.projection D.mark :=
  actualSmoothSectionNeighbourhood_of_closedAffineBase D.projection D.mark
    (fun v _ x hx => D.smooth_on_affine v x hx)

end SectionExpansion

end WP.AlgebraicGeometry.MarkedCurves
