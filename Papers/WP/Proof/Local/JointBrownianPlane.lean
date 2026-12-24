import Papers.WP.Proof.Local.OriginalWPWindowTests
import Papers.WP.Proof.Local.OriginalWPRadialLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePortalLaw

/-! The WP Brownian plane and its radial volume law on the original geometric family.
The minimum-distance identity comes from the labelled plane tree, the angle and area
bounds from the original marked cores, and absolute continuity from the snake head. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

theorem jointPlaneRadialAC :
    type_of% (original_plane_radial_ac published_minimum) :=
  original_plane_radial_ac published_minimum

theorem jointWPFamilyGrid :
    type_of% (originalWPFamilyGrid published_minimum) :=
  originalWPFamilyGrid published_minimum

theorem jointWPFiniteCorrespondence :
    type_of% (originalWPFiniteCorrespondence published_minimum) :=
  originalWPFiniteCorrespondence published_minimum

theorem jointWPSharedMetric :
    type_of% (originalWPSharedMetric published_minimum) :=
  originalWPSharedMetric published_minimum

theorem jointWPFinitaryLimit :
    type_of% (originalWPFinitaryLimit published_minimum) :=
  originalWPFinitaryLimit published_minimum

theorem jointWPIntermediateNormalization :
    type_of% (originalWPIntermediateNormalization published_minimum) :=
  originalWPIntermediateNormalization published_minimum

theorem jointWPWindowTests :
    type_of% (originalWPWindowTests published_minimum) :=
  originalWPWindowTests published_minimum

theorem jointWPTheorem21_1 :
    type_of% (originalWPTheorem21_1 published_minimum) :=
  originalWPTheorem21_1 published_minimum

theorem jointWPCorollary21_2 :
    type_of% (originalWPCorollary21_2 published_minimum) :=
  originalWPCorollary21_2 published_minimum

end WP.V5.Brownian.BC.WPQStarClassCoupling
