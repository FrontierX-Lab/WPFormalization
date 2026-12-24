import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPantsCrossingArc
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ReturningArcDiskExclusion

/-! A same-cuff excursion of an original geodesic cannot close to a
contractible loop by following that genuine cuff. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.CutTree WP.V5.Stage1.DisjointCarriers
open WP.V5.Stage1.LeafNeighborhood
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.External.ShortLoopStraighteningGeometry

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}

/-- A geodesic arc through an original pants interior cannot make a
contractible loop with any return path along one of its incident cuffs. -/
theorem actual_pants_returning_arc_cannot_close_to_point
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (D : ReferencePants R P g) (a : PSLAxis R.val) (s t : ℝ) (hst : s < t)
    (hInterior : MapsTo (projection R.val ∘ a.axis) (Ioo s t) (surfaceCutComplement D.axis))
    (i : Fin (pantsDimension g n)) :
    let b := fun u : ℝ => a.axis (s+u)
    let π := OrbitSurface.projection l.group
    ∀ (p : Path (π (b (t-s))) (π (b 0))),
      range p ⊆ Classes.trace l.group (prescribedNativeTuple R.val l D.axis i) →
      ∀ z : OrbitSurface l.group,
        ¬ (returningArcWaistLoop l.group b
          (a.isometry.continuous.comp (continuous_const.add continuous_id)) (t-s) p).FreelyHomotopic
          ⟨ContinuousMap.const _ z,rfl⟩ := by
  intro b π p hp z
  let K := prescribedNativeTuple R.val l D.axis
  have hK := prescribedNativeTuple_simple_disjoint R.val l D.axis ⟨D.simple,D.disjoint⟩
  have hb : Isometry b := a.isometry.comp (isometry_add_left s)
  have hAway (u : ℝ) (hu : u ∈ Ioo 0 (t-s)) : π (b u) ∉ Classes.trace l.group (K i) := by
    intro hMem
    let e := WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph R.val l
    have hTrace : e '' Classes.trace l.group (K i) = curveTrace (D.axis i) :=
      prescribedNativeTuple_trace R.val l D.axis i
    have hProj : projection R.val (a.axis (s+u)) ∈ curveTrace (D.axis i) :=
      hTrace ▸ mem_image_of_mem (f := e) hMem
    have hu' : s+u ∈ Ioo s t := ⟨by linarith [hu.1],by linarith [hu.2]⟩
    exact hInterior hu' i hProj
  exact moving_edge_returning_arc_closed_along_waist_noncontractible l.group (K i)
    (hK.2.1 i) b hb (t-s) (sub_pos.mpr hst) hAway p hp z

end WP.V5.BoundaryRelabelProposal
