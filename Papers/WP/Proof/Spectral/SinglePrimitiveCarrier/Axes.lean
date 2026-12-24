import Papers.WP.Proof.Spectral.Funnel.NativeConjugacy.NativeDeckCoordinates
import Papers.WP.Proof.Spectral.Funnel.IntrinsicConjugate.EquivariantPrimitiveAxis
import Papers.WP.Proof.External.PantsFamilyUniqueness

/-! Actual primitive catalogues between two core realizations. Neither a
primitive equivalence nor a filling/statistical equality is supplied. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
namespace WP.V5.Stage1.PrimitiveCarrier
open Set WP.External.HyperbolicPacking WP.External.PantsCluster
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedSource
open WP.V5.Spectral.NativeCoreConjugacyProof WP.V5.Spectral.IntrinsicConjugateProof
open WP.V5.Stage1.CoherentLift
open scoped UpperHalfPlane MatrixGroups

variable {B E : BorderedGeometry.{u,v}} {Gamma Lambda : SurfaceGroup}
    (CS : CoreCoordinateRealization B.surface Gamma)
    (CU : CoreCoordinateRealization E.surface Lambda) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group)

def nativeAxis (a : PrimitiveAxis B.surface.Γ B.surface.domain) :
    PrimitiveAxis E.surface.Γ E.surface.domain :=
  transportAxis (nativeDeckEquiv CS CU C hC) (nativePlane CS CU C)
    (native_deck_action CS CU C hC)
    (fun _ hz => (native_domain_map CS CU C hC) ▸ mem_image_of_mem _ hz) a

def inverseNativeAxis (a : PrimitiveAxis E.surface.Γ E.surface.domain) :
    PrimitiveAxis B.surface.Γ B.surface.domain :=
  transportAxis (nativeDeckEquiv CS CU C hC).symm (nativePlane CS CU C).symm
    (inverse_action _ _ (native_deck_action CS CU C hC))
    (inverse_domain _ (native_domain_map CS CU C hC)) a

def nativePrimitive (a : B.curves.Primitive) : E.curves.Primitive :=
  E.curves.classOf (nativeAxis CS CU C hC (B.curves.representative a))

lemma nativePrimitive_injective : Function.Injective (nativePrimitive CS CU C hC) := by
  intro a b hab
  have ht := (E.curves.class_eq_iff _ _).mp hab
  have hs := (conjugateOrInverse_map (nativeDeckEquiv CS CU C hC) _ _).mp ht
  have he := (B.curves.class_eq_iff _ _).mpr hs
  simpa only [B.curves.class_representative] using he

lemma nativePrimitive_surjective : Function.Surjective (nativePrimitive CS CU C hC) := by
  intro b
  let a := inverseNativeAxis CS CU C hC (E.curves.representative b)
  refine ⟨B.curves.classOf a,?_⟩
  have hr := (B.curves.class_eq_iff (B.curves.representative (B.curves.classOf a)) a).mp
    (B.curves.class_representative (B.curves.classOf a))
  have ht := (conjugateOrInverse_map (nativeDeckEquiv CS CU C hC) _ _).mpr hr
  have he : nativeDeckEquiv CS CU C hC a.deck=(E.curves.representative b).deck :=
    (nativeDeckEquiv CS CU C hC).apply_symm_apply _
  rw [he] at ht
  let target:=nativeAxis CS CU C hC (B.curves.representative (B.curves.classOf a))
  have ht' : conjugateOrInverse target.deck (E.curves.representative b).deck := ht
  change E.curves.classOf target=b
  exact ((E.curves.class_eq_iff target (E.curves.representative b)).mpr ht').trans
    (E.curves.class_representative b)

def nativePrimitiveEquiv : B.curves.Primitive ≃ E.curves.Primitive :=
  Equiv.ofBijective (nativePrimitive CS CU C hC)
    ⟨nativePrimitive_injective CS CU C hC,nativePrimitive_surjective CS CU C hC⟩

lemma nativePrimitive_length (a : B.curves.Primitive) :
    E.curves.length (nativePrimitiveEquiv CS CU C hC a)=B.curves.length a :=
  E.curves.period_class _

lemma nativePrimitive_trace (a : B.curves.Primitive) :
    E.curves.trace (nativePrimitiveEquiv CS CU C hC a)=
      nativePointIsometry CS CU C hC '' B.curves.trace a := by
  change E.surface.project '' range (E.curves.representative
    (E.curves.classOf (nativeAxis CS CU C hC (B.curves.representative a)))).axis=_
  rw [E.curves.trace_class]
  ext p
  constructor
  · rintro ⟨z,⟨t,rfl⟩,rfl⟩
    refine ⟨B.surface.project ((B.curves.representative a).axis t),⟨_,⟨t,rfl⟩,rfl⟩,?_⟩
    exact native_projection CS CU C hC _ ((B.curves.representative a).in_domain t)
  · rintro ⟨q,⟨z,⟨t,rfl⟩,rfl⟩,rfl⟩
    refine ⟨_,⟨t,rfl⟩,?_⟩
    exact (native_projection CS CU C hC _ ((B.curves.representative a).in_domain t)).symm

/-- Despite its historical name, PantsIsometry contains no pants hypothesis:
it is precisely an actual point isometry with the induced full primitive map. -/
def nativeMarkedIsometry : PantsIsometry B E where
  point := nativePointIsometry CS CU C hC
  primitive := nativePrimitiveEquiv CS CU C hC
  length := nativePrimitive_length CS CU C hC
  trace := nativePrimitive_trace CS CU C hC

end WP.V5.Stage1.PrimitiveCarrier
