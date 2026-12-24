import Papers.WP.Proof.Geometry.ActualCoreAmbientCut.AxisClass
import Papers.WP.Proof.Geometry.ActualCoreAmbientCut.BoundaryLines
import Papers.WP.Proof.Geometry.ActualCoreAmbientBoundary.Primitive

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.CoreAmbientCut
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge Axial ConvexDomain

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive) (z : ℍ)
  (hz : B.surface.project z ∈ carrier B s)
local notation "C" => CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)
local notation "Γ" => SL2Lift.group (CarrierNative.inheritedLift B hc l s z hz)
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
local instance : DiscreteTopology Γ := CarrierNative.inheritedLift_discrete B hc l s z hz
local instance : IsCancelSMul Γ ℍ := CarrierNative.inheritedLift_free B hc l s z hz

/-- Genuine original ambient classes of the native catalogue. This map
need not be injective: both formal sides of one ambient edge are kept
in the native catalogue. -/
def promoteNativeClass (o : ℍ) (ho : o ∈ interior C) (c : Classes.Primitive Γ) :
    Classes.Primitive l.group :=
  Classes.classOf l.group (BoundaryPrimitive.promoteNativeAxis B hc l s z hz o ho
    (Classes.representative Γ c))

theorem promoteNativeClass_length (o : ℍ) (ho : o ∈ interior C) (c : Classes.Primitive Γ) :
    Classes.length l.group (promoteNativeClass B hc l s z hz o ho c) = Classes.length Γ c := by
  rw [promoteNativeClass, Classes.length_classOf]
  rfl

/-- Individual simplicity on the full physical ambient period. -/
theorem promoteNativeClass_simple (o : ℍ) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (c : Classes.Primitive Γ)
    (hu : range (Classes.representative Γ c).axis ⊆ frontier C) :
    Set.InjOn (OrbitSurface.projection l.group ∘
      (Classes.representative l.group (promoteNativeClass B hc l s z hz o ho c)).axis)
      (Ico 0 (Classes.length l.group (promoteNativeClass B hc l s z hz o ho c))) := by
  have h := (PrimitiveTransport.primitiveEquiv_simpleTrace_iff B hc l
    (CoreAmbientBoundary.ambientPrimitive B hc l s z hz o ho (Classes.representative Γ c))).mp
    (CoreAmbientBoundary.ambientPrimitive_simple B hc l s z hz o ho hgeo
      (Classes.representative Γ c) hu)
  simpa only [CoreAmbientBoundary.ambientPrimitive, Equiv.apply_symm_apply, promoteNativeClass] using h

/-- DISTINCT AMBIENT primitive images of actual native boundary axes
have disjoint full traces. Repeated native slots mapping to the same
ambient primitive are explicitly allowed. -/
theorem promoteNativeClass_disjoint (o : ℍ) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (c d : Classes.Primitive Γ)
    (hcF : range (Classes.representative Γ c).axis ⊆ frontier C)
    (hdF : range (Classes.representative Γ d).axis ⊆ frontier C)
    (hne : promoteNativeClass B hc l s z hz o ho c ≠ promoteNativeClass B hc l s z hz o ho d) :
    Disjoint (Classes.trace l.group (promoteNativeClass B hc l s z hz o ho c))
      (Classes.trace l.group (promoteNativeClass B hc l s z hz o ho d)) := by
  let u := Classes.representative Γ c
  let v := Classes.representative Γ d
  let uA := BoundaryPrimitive.promoteNativeAxis B hc l s z hz o ho u
  let vA := BoundaryPrimitive.promoteNativeAxis B hc l s z hz o ho v
  rw [promoteNativeClass, promoteNativeClass, Classes.trace_classOf, Classes.trace_classOf]
  apply Set.disjoint_left.mpr
  rintro p ⟨x, ⟨r, rfl⟩, hr⟩ ⟨y, ⟨t, rfl⟩, ht⟩
  obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff l.group _ _).mp (ht.trans hr.symm)
  let g := (deckEquiv Γ).symm u.deck
  let k := (deckEquiv Γ).symm v.deck
  have hdu : u.deck = deckEquiv Γ g := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have hdv : v.deck = deckEquiv Γ k := ((deckEquiv Γ).apply_symm_apply v.deck).symm
  have hg := representedAxis_hyperbolic Γ u g hdu
  have hk := representedAxis_hyperbolic Γ v k hdv
  let P := Classification.conjugator g hg
  let Q := Classification.conjugator k hk
  have hru : range u.axis = range (conjugateAxis P) := representedAxis_range_eq Γ u g hg hdu
  have hrv : range v.axis = range (conjugateAxis Q) := representedAxis_range_eq Γ v k hk hdv
  have hP : range (conjugateAxis P) ⊆ frontier C := hru ▸ hcF
  have hQ : range (conjugateAxis Q) ⊆ frontier C := hrv ▸ hdF
  obtain ⟨r', hr'⟩ := hru ▸ mem_range_self (f := u.axis) r
  obtain ⟨t', ht'⟩ := hrv ▸ mem_range_self (f := v.axis) t
  have he : a • conjugateAxis Q t' = conjugateAxis P r' := by
    rw [hr', ht']
    exact ha
  have hline := boundary_lines_eq_of_contact B hc l s z hz o ho hgeo Q P hQ hP a t' r' he
  have htranslate : ∀ x ∈ range vA.axis, a • x ∈ range uA.axis := by
    intro x hx
    change x ∈ range v.axis at hx
    obtain ⟨w, hw⟩ := hrv ▸ hx
    change a • x ∈ range u.axis
    rw [hru, ← hline]
    refine ⟨w, ?_⟩
    simpa only [conjugateAxis, mul_smul, Subgroup.smul_def] using congrArg (fun y : ℍ => a • y) hw
  exact hne (class_eq_of_translated_axis l.group uA vA a htranslate)

end WP.V5.Stage1.CoreAmbientCut
