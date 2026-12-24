import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedRefine

/-! Both sides of an uncut cuff land in a single common chamber. -/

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

open WP.V5.CutFillingNonsimple
namespace Shore

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  (F : Finset (Classes.Primitive l.group))


theorem uncut_region (c t : Classes.Primitive l.group)
    (ht : t ∈ F) (hdis : Disjoint (Classes.trace l.group c) (Classes.trace l.group t))
    (v : l.group) (z : ℍ) (hz : z ∈ cutOpen l.group F)
    (hv : axisLift l.group c v ⊆ frontier (pieceDomain l.group F z)) :
    (l.equivalence v)⁻¹ • cutComponent l.group {t} z =
      cutComponent l.group {t} ((Classes.representative l.group c).axis 0) := by
  let w := (Classes.representative l.group c).axis 0
  have hw : v • w ∈ axisLift l.group c v := ⟨w,⟨0,rfl⟩,rfl⟩
  have he : v • w ∈ cutOpen l.group {t} := by
    rintro ⟨d,hd,h⟩
    have hx : OrbitSurface.projection l.group (v • w) ∈ Classes.trace l.group c := by
      rw [← projection_axisLift l.group c v]
      exact ⟨_,hw,rfl⟩
    rw [Finset.mem_singleton.mp hd] at h
    exact Set.disjoint_left.mp hdis hx h
  have hs : ({t} : Finset (Classes.Primitive l.group)) ⊆ F :=
    Finset.singleton_subset_iff.mpr ht
  have hh := cutOpen_antitone l.group hs hz
  have hm : v • w ∈ cutComponent l.group {t} z := by
    rw [← pieceDomain_inter_cutOpen l.group {t} z hh]
    exact ⟨closure_mono (connectedComponentIn_mono z (cutOpen_antitone l.group hs))
      ((pieceDomain_closed l.group F z).frontier_subset (hv hw)),he⟩
  have hx : cutComponent l.group {t} z = cutComponent l.group {t} (v • w) :=
    connectedComponentIn_eq hm
  rw [hx,← map_inv,translate_region R l _ _ he,inv_smul_smul]

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
