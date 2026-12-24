import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPresentationOn
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealCohomology

/-! A single actual stable atlas carrying the marked lines and logarithmic determinant line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)

def domains (hr : 2 < 2 * g + n) : Pieces (families hr) (WP.dimension g n) :=
  (Deligne.simultaneous_pieces (families hr) (WP.dimension g n) hr).choose

def frames (hr : 2 < 2 * g + n) : (domains hr).DetFrames := fun i =>
  ((Deligne.simultaneous_pieces (families hr) (WP.dimension g n) hr).choose_spec i).some

def comparisons (hr : 2 < 2 * g + n) : (domains hr).Pairs :=
  (domains hr).pairs (atlas hr) hr

def charts (hr : 2 < 2 * g + n) : Presentation g n :=
  presentationOn (atlas hr) hr (domains hr)

theorem finiteType (i : Charts hr) : LocallyOfFiniteType (families hr i).ground := by
  have : Smooth (families hr i).ground :=
    SmoothOfRelativeDimension.smooth (WP.dimension g n) _
  infer_instance

theorem has_cutoffs : ∃ L : Type, Nonempty ((domains hr).Cutoffs L) := by
  let _ := finiteType hr
  exact (domains hr).exists_cutoffs (comparisons hr)

def cutoffs (hr : 2 < 2 * g + n) : (domains hr).Cutoffs (has_cutoffs hr).choose :=
  (has_cutoffs hr).choose_spec.some

def connections (hr : 2 < 2 * g + n) : (charts hr).Connections := by
  let _ := finiteType hr
  exact fun i => (cutoffs hr).connection (comparisons hr) i

def logarithmicLine (hr : 2 < 2 * g + n) : OpenComplexLineFrames (charts hr).C :=
  Pieces.detReal (comparisons hr) (frames hr)

def logarithmicConnection (hr : 2 < 2 * g + n) :
    OpenComplexLineConnection (charts hr).C (logarithmicLine hr) :=
  (cutoffs hr).detConnection (comparisons hr) (frames hr)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
