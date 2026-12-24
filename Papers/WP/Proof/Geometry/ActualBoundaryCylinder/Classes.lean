import Papers.WP.Proof.Geometry.ActualBoundaryCylinder.Clip
import Papers.WP.Proof.External.ShortBorderedPeripheralGeometry
import Papers.WP.Proof.External.ShortFullFillingGeometry
import Papers.WP.Proof.Critical.ShortConfigurationRecordingLoopLength

/-! OWN whole boundary-cylinder primitive classification by a genuinely
constructed finite annulus. No FullFilling or carrier equality is a field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
universe u v
namespace WP.V5.Stage1.BoundaryCylinder
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortFullFillingGeometry
open WP.External.ShortBorderedLoopGeometry WP.External.ShortBorderedPeripheralGeometry
open WP.Critical.ShortConfiguration

/-- A full closed primitive lying in a genuine boundary filling cylinder
is the ORIGINAL physical boundary class. Compactness produces the actual
annulus before the already approved annular axial-class theorem is used. -/
theorem primitive_in_boundary_cylinder (B:BorderedGeometry.{u,v}) (R:BoundaryRealization B)
    (LS:BorderedLoopStraighteningClassics B R) (PP:BorderedPeripheralClassics B R)
    (j:Fin B.boundaries) (C:Set B.surface.Point)
    (e:(LoopCircle×Ici (0:ℝ))≃ₜC)
    (hz:Set.range (fun z:LoopCircle=>(e (z,⟨0,by simp⟩)).val)=B.curves.trace (R.curve j))
    (delta:B.curves.Primitive) (hd:B.curves.trace delta⊆C) : delta=R.curve j := by
  let f:=primitiveLoop B (R.curve j)
  have hf:f.Simple:=primitiveLoop_simple B (R.curve j) (R.simple j)
  have hz0:Set.range (fun z:LoopCircle=>(e (z,⟨0,by simp⟩)).val)=f.trace:=by
    simpa only [f,primitiveLoop_trace] using hz
  have hd0:(primitiveLoop B delta).trace⊆C:=by rwa [primitiveLoop_trace]
  obtain ⟨g,A,hA⟩:=exists_containing_annulus f hf C e hz0 (primitiveLoop B delta) hd0
  have hpos:f.PositiveHomotopyLength:=
    ⟨B.curves.length (R.curve j),(B.curves.representative (R.curve j)).period_pos,
      fun g hg=>LS.length_minimal (R.curve j) g hg⟩
  have htrace:B.curves.trace delta⊆Set.range A.map:=by
    simpa only [primitiveLoop_trace] using hA
  exact (LS.class_eq delta (R.curve j)).mp (PP.annulus_axial_class f g A delta hf hpos htrace)

/-- The unindexed original FullFilling boundary alternative is exhausted
by the complete actual physical boundary catalogue. -/
theorem primitive_in_boundary_filling_cylinder (B:BorderedGeometry.{u,v}) (R:BoundaryRealization B)
    (LS:BorderedLoopStraighteningClassics B R) (PP:BorderedPeripheralClassics B R)
    (C:Set B.surface.Point) (hC:IsBoundaryFillingCylinder B R C)
    (delta:B.curves.Primitive) (hd:B.curves.trace delta⊆C) :
    ∃j:Fin B.boundaries,delta=R.curve j := by
  obtain ⟨j,e,hz⟩:=hC
  exact ⟨j,primitive_in_boundary_cylinder B R LS PP j C e hz delta hd⟩

end WP.V5.Stage1.BoundaryCylinder
