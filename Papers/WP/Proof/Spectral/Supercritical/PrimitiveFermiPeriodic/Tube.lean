import Papers.WP.Proof.Spectral.Supercritical.PrimitiveFermiPeriodic.Angle
import Papers.WP.Proof.Geometry.ActualFiniteNeckDirichlet.FiniteNeckEnergy
import Papers.WP.Proof.Geometry.ActualCutTrimmedMass.ActualTrimmedPrimitiveCollars
import Papers.WP.Proof.Geometry.ActualSimpleCollarArea

/-! Whole physical metric collar = SAME primitive Fermi period-cell image.
This is a SET identity before area/Dirichlet integration, not an inference
from equal area or period and not a global strip injectivity assertion. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Metric
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Stage1.PrimitiveFermiPeriodic
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut Axial Axial.Classification
open WP.Geometry.HyperbolicCollar

variable (Gamma : Subgroup SL(2,ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]

omit [DiscreteTopology Gamma] in
/-- The ORIGINAL primitive length and ORIGINAL actual SL frame, pointwise. -/
theorem actual_primitive_fermi_symm_formula (c : Classes.Primitive Gamma) (r theta : ℝ) :
    (actualPrimitiveFermiChart Gamma c).symm (r,theta)=
      conjugator (primitiveFermiDeck Gamma c) (primitiveFermiDeck_hyperbolic Gamma c) •
        fermiPoint r (Classes.length Gamma c*theta) := by
  have hper : Classes.length Gamma c=translationLength (primitiveFermiDeck Gamma c : SL(2,ℝ)) :=
    representedAxis_period_eq Gamma (Classes.representative Gamma c) (primitiveFermiDeck Gamma c)
      ((deckEquiv Gamma).apply_symm_apply (Classes.representative Gamma c).deck).symm
  apply (actualPrimitiveFermiChart Gamma c).injective
  rw [Homeomorph.apply_symm_apply,hper]
  exact (axialFermiChart_frame (primitiveFermiDeck Gamma c) (primitiveFermiDeck_hyperbolic Gamma c) (r,theta)).symm

omit [DiscreteTopology Gamma] in
/-- The exact original period cell in the true conjugator frame. -/
theorem actual_primitive_fermi_cell_eq_frame (c : Classes.Primitive Gamma) (R : ℝ) :
    (actualPrimitiveFermiChart Gamma c).symm '' (Ioo (-R) R ×ˢ Ico (0:ℝ) 1)=
      conjugatedFermiPeriodStrip
        (conjugator (primitiveFermiDeck Gamma c) (primitiveFermiDeck_hyperbolic Gamma c))
        (Classes.length Gamma c) R := by
  rw [conjugatedFermiPeriodStrip,fermiPeriodStrip,image_image]
  congr 1
  funext p
  exact actual_primitive_fermi_symm_formula Gamma c p.1 p.2

omit [DiscreteTopology Gamma] in
/-- The WHOLE upstairs physical metric tube, before any quotient. -/
theorem actual_primitive_fermi_radial_tube (c : Classes.Primitive Gamma) (R : ℝ) :
    (actualPrimitiveFermiChart Gamma c).symm '' (Ioo (-R) R ×ˢ (univ:Set ℝ))=
      {x | infDist x (range (hyperbolicAxis (primitiveFermiDeck Gamma c)
        (primitiveFermiDeck_hyperbolic Gamma c)))<R} := by
  ext x
  rw [Set.mem_ofPred_eq,actual_upstairs_distance_Fermi]
  change x∈(actualPrimitiveFermiChart Gamma c).symm '' (Ioo (-R) R ×ˢ (univ:Set ℝ))↔
    |(actualPrimitiveFermiChart Gamma c x).1|<R
  constructor
  · rintro ⟨p,hp,rfl⟩
    rw [Homeomorph.apply_symm_apply]
    exact abs_lt.mpr hp.1
  · intro hx
    exact ⟨actualPrimitiveFermiChart Gamma c x,⟨abs_lt.mp hx,mem_univ _⟩,
      Homeomorph.symm_apply_apply _ x⟩

/-- The literal ambient trimming collar is its SAME full period1 image.
No height/injectivity assumption, finite-area assumption or zero-mode removal. -/
theorem actual_primitive_trimming_collar_eq_period_image (c : Classes.Primitive Gamma) (b : ℝ) :
    actualPrimitiveTrimmingCollar Gamma c b=
      OrbitSurface.projection Gamma '' ((actualPrimitiveFermiChart Gamma c).symm ''
        (Ioo (-physicalTrimmingRadius (Classes.length Gamma c) b)
          (physicalTrimmingRadius (Classes.length Gamma c) b) ×ˢ Ico (0:ℝ) 1)) := by
  let R:=physicalTrimmingRadius (Classes.length Gamma c) b
  have htrace : Classes.trace Gamma c=OrbitSurface.projection Gamma ''
      range (hyperbolicAxis (primitiveFermiDeck Gamma c) (primitiveFermiDeck_hyperbolic Gamma c)) :=
    representedAxis_projected_trace_eq Gamma (Classes.representative Gamma c)
      (primitiveFermiDeck Gamma c) (primitiveFermiDeck_hyperbolic Gamma c)
      ((deckEquiv Gamma).apply_symm_apply (Classes.representative Gamma c).deck).symm
  calc
    _=OrbitSurface.projection Gamma '' {x | infDist x (range
        (hyperbolicAxis (primitiveFermiDeck Gamma c) (primitiveFermiDeck_hyperbolic Gamma c)))<R} := by
      rw [actualPrimitiveTrimmingCollar,htrace,projection_image_metric_tube Gamma _ (range_nonempty _) R]
    _=OrbitSurface.projection Gamma '' ((actualPrimitiveFermiChart Gamma c).symm ''
        (Ioo (-R) R ×ˢ (univ:Set ℝ))) := by rw [actual_primitive_fermi_radial_tube]
    _=_ := actual_primitive_fermi_period_cell_saturation Gamma c (Ioo (-R) R)

/-- Exact SET identification with the existing full-collar mass/energy API. -/
theorem actual_primitive_trimming_collar_eq_actualCollarImage (c : Classes.Primitive Gamma) (b : ℝ) :
    actualPrimitiveTrimmingCollar Gamma c b=
      actualCollarImage Gamma
        (conjugator (primitiveFermiDeck Gamma c) (primitiveFermiDeck_hyperbolic Gamma c))
        (Classes.length Gamma c) (physicalTrimmingRadius (Classes.length Gamma c) b) := by
  rw [actual_primitive_trimming_collar_eq_period_image,actual_primitive_fermi_cell_eq_frame]
  rfl

end WP.V5.Stage1.PrimitiveFermiPeriodic
