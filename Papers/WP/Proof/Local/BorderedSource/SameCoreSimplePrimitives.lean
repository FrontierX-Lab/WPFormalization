import Papers.WP.Proof.Local.BorderedSource.SameCorePrimitiveEquivalence
import Papers.WP.Proof.Local.BorderedSource.NativeSimpleAxis

/-! Actual simplicity uses the same primitive orbit in two core
realizations, even if they choose different phases or orientations. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

private theorem marked_core_simple_transport {Γ : SurfaceGroup} (a b : PSLAxis Γ)
    (h : pslConjugateOrInverse a.deck b.deck) (hp : a.period = b.period)
    (hSimple : InjOn (markedAxisCorePoint a) (Ico 0 a.period)) :
    InjOn (markedAxisCorePoint b) (Ico 0 b.period) := by
  have hA : InjOn (projection Γ ∘ a.axis) (Ico 0 a.period) :=
    fun _ hs _ ht he => hSimple hs ht (Subtype.ext he)
  intro s hs t ht he
  exact marked_axis_simple_of_same_class a b h hp hA hs ht (congrArg Subtype.val he)

universe u v x y

/-- Simplicity of the native curve depends only on the same marked finite
geodesic orbit, so it is preserved in both physical realizations. -/
theorem sameMarkedCorePrimitiveEquiv_simple_iff
    {B : BorderedGeometry.{u,v}} {D : BorderedGeometry.{x,y}} {Γ : SurfaceGroup}
    (C : CoreCoordinateRealization B.surface Γ) (K : CoreCoordinateRealization D.surface Γ)
    (c : B.curves.Primitive) :
    SimpleTrace D (sameMarkedCorePrimitiveEquiv C K c) ↔ SimpleTrace B c := by
  let d := sameMarkedCorePrimitiveEquiv C K c
  let a := C.markedAxisEquiv.symm (B.curves.representative c)
  let b := K.markedAxisEquiv.symm (D.curves.representative d)
  have hda : D.curves.classOf (K.markedAxisEquiv a) = d := rfl
  have hdb : D.curves.classOf (K.markedAxisEquiv b) = d := by
    rw [K.markedAxisEquiv.apply_symm_apply (D.curves.representative d)]
    exact D.curves.class_representative d
  have hab := (K.marked_axis_class_eq_iff D.curves a b).mp (hda.trans hdb.symm)
  have hba := (K.marked_axis_class_eq_iff D.curves b a).mp (hdb.trans hda.symm)
  have ha := (K.marked_axis_class_length_trace D.curves a).1
  have hb := (K.marked_axis_class_length_trace D.curves b).1
  rw [hda] at ha
  rw [hdb] at hb
  have hP := (sameMarkedCorePrimitiveEquiv_length_trace C K c).1
  change D.curves.length d = B.curves.length c at hP
  rw [CoreCoordinateRealization.native_simple_iff_marked D K d,
    CoreCoordinateRealization.native_simple_iff_marked B C c]
  change InjOn (markedAxisCorePoint b) (Ico 0 (D.curves.length d)) ↔
    InjOn (markedAxisCorePoint a) (Ico 0 (B.curves.length c))
  rw [← hP, ha]
  exact ⟨fun hs => marked_core_simple_transport b a hba (hb.symm.trans ha)
    (by simpa only [← ha,hb] using hs),
    fun hs => by
      have h := marked_core_simple_transport a b hab (ha.symm.trans hb) hs
      simpa only [← ha,hb] using h⟩

end WP.V5.Local.BorderedSource
