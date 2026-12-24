import Papers.WP.Proof.AlgebraicGeometry.ActualComplexStableMarkedPsi
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneIndependence

/-! A simultaneous presentation can be taken on any chosen system of affine pieces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}

def presentationOn {Y : ι → Family g n} [∀ i, SmoothOfRelativeDimension (dimension g n)
    (Y i).ground] (hY : StableMarkedFamilyOver.chartAtlas Y) (hr : 2 < 2 * g + n)
    (P : Pieces Y (dimension g n)) : Presentation g n := by
  let R := P.pairs hY hr
  let _ (i : ι) : LocallyOfFiniteType (Y i).ground := by
    have : Smooth (Y i).ground := SmoothOfRelativeDimension.smooth (dimension g n) _
    infer_instance
  refine ⟨Index Y, Pieces.Arrow R, Pieces.realDiagram R, Pieces.realMarked R,
    Pieces.realFrames R, ?_, Pieces.real_covers R hY, Pieces.real_overlap_iff R,
    fun a => (R a.i a.j).universal, fun a => (R a.i a.j).finite,
    fun a => (R a.i a.j).left, fun a => (R a.i a.j).right, ?_⟩
  · intro i x y h
    apply Subtype.ext
    apply (complexify (dimension g n)).injective
    exact (P i).coordinates.injOn x.property y.property h
  · exact fun a => ⟨a.branch.change, rfl, rfl, a.branch.analytic, a.branch.analytic_inv⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
