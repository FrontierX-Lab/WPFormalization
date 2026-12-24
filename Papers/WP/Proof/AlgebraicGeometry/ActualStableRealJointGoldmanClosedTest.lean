import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedGerm

/-! A smooth compactly supported partition of unity meeting no translated waist other than
  itself. -/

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


include ha in
theorem waist_test {X : Type} [TopologicalSpace X] [CompactSpace X] (p : ℂ → X)
    (ho : ∀ V : Set ℂ, IsOpen V → V ⊆ upper → IsOpen (p '' V))
    (hu : ∀ x : X, ∃ z ∈ upper, p z = x)
    (he : ∀ z ∈ upper, ∀ y ∈ upper, p z = p y ↔ ∃ g : Deck Γ, coverMove S g z = y) :
    ∃ w : ℂ → ℝ, Weight upper (coverMove S) w ∧ ∀ z ∈ tsupport w, liftPoint S z ∈ zone a := by
  let U := upper ∩ liftPoint S ⁻¹' zone a
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact inter_mem (upper_open.mem_nhds hz.1)
      ((lift_cont S hz.1).preimage_mem_nhds ((zone_open S ha).mem_nhds hz.2))
  have hp (x : X) : ∃ z ∈ U, p z = x := by
    obtain ⟨z,hz,rfl⟩ := hu x
    obtain ⟨g,hg⟩ := zone_orbit a (liftPoint S z)
    have hd := (moving S).inside g z hz
    exact ⟨_,⟨hd,by change liftPoint S (coverMove S g z) ∈ zone a; rw [lift_move]; exact hg⟩,
      ((he z hz _ hd).mpr ⟨g,rfl⟩).symm⟩
  obtain ⟨b,hb,hk,hd,hn,hpos⟩ := compact_seed p ho hU inter_subset_left hp
  obtain ⟨w,hw,hw'⟩ := (moving S).normalize hk (hd.trans inter_subset_left) hb hn (by
    intro z hz
    obtain ⟨y,hy,heq,hp⟩ := hpos (p z)
    obtain ⟨g,rfl⟩ := (he z hz y hy.1).mp heq.symm
    exact ⟨g,hp⟩)
  exact ⟨w,hw,fun _ hz => (hd (hw' hz)).2⟩

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
