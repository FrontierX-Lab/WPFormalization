import Papers.WP.Proof.Spectral.Funnel.NativeSLPrimitive.NativeCoreSLAxes

/-! Complete native primitive geodesics are genuinely equivalent to the
EXISTING literal SL primitive classes, even though the native domain is a core.
No second primitive catalog, filling result or spectral conclusion is assumed. -/
noncomputable section
set_option autoImplicit false
universe u v
namespace WP.V5.Spectral.NativeSLPrimitiveProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel
open PrimitiveAxisBridge Set
open scoped UpperHalfPlane MatrixGroups

variable {S : QuotientSurface.{u}} {Gamma Lambda : SurfaceGroup}
    (A : PrimitiveGeometry.{u,v} S) (CS : CoreCoordinateRealization S Gamma) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group)
    (l : SL2Lift Lambda.val.group)

def nativePrimitiveToSL (a : A.Primitive) : Classes.Primitive l.group :=
  Classes.classOf l.group (nativeAxisToSL CS C hC l (A.representative a))

lemma nativePrimitiveToSL_injective : Function.Injective (nativePrimitiveToSL A CS C hC l) := by
  intro a b hab
  have hr := (Classes.class_eq_iff l.group _ _).mp hab
  have hs := (conjugateOrInverse_map (nativeSLDeckEquiv CS C hC l) _ _).mp hr
  have he := (A.class_eq_iff _ _).mpr hs
  simpa only [A.class_representative] using he

lemma nativePrimitiveToSL_surjective : Function.Surjective (nativePrimitiveToSL A CS C hC l) := by
  intro b
  let a := SLaxisToNative CS C hC l (Classes.representative l.group b)
  refine ⟨A.classOf a,?_⟩
  have hr : conjugateOrInverse (A.representative (A.classOf a)).deck a.deck :=
    (A.class_eq_iff (A.representative (A.classOf a)) a).mp (A.class_representative (A.classOf a))
  let e := nativeSLDeckEquiv CS C hC l
  have ht : conjugateOrInverse (e (A.representative (A.classOf a)).deck) (e a.deck) :=
    (conjugateOrInverse_map e _ _).mpr hr
  have he : e a.deck=(Classes.representative l.group b).deck := e.apply_symm_apply _
  rw [he] at ht
  let target := nativeAxisToSL CS C hC l (A.representative (A.classOf a))
  have ht' : conjugateOrInverse target.deck (Classes.representative l.group b).deck := ht
  change Classes.classOf l.group target=b
  exact ((Classes.class_eq_iff l.group target (Classes.representative l.group b)).mpr ht').trans
    (Classes.class_representative l.group b)

def nativePrimitiveSLEquiv : A.Primitive ≃ Classes.Primitive l.group :=
  Equiv.ofBijective (nativePrimitiveToSL A CS C hC l)
    ⟨nativePrimitiveToSL_injective A CS C hC l,nativePrimitiveToSL_surjective A CS C hC l⟩

lemma nativePrimitiveSLEquiv_length [IsCancelSMul l.group ℍ] (a : A.Primitive) :
    Classes.length l.group (nativePrimitiveSLEquiv A CS C hC l a)=A.length a :=
  Classes.period_class l.group _

include A CS C hC in
/-- Finiteness of ALL actual SL primitive axial classes below every real
cutoff follows from the complete original catalog, not a selected sublist. -/
lemma actual_SL_short_finite [IsCancelSMul l.group ℍ] (L : ℝ) :
    {a : Classes.Primitive l.group | Classes.length l.group a ≤ L}.Finite := by
  have he : {a : Classes.Primitive l.group | Classes.length l.group a ≤ L}=
      nativePrimitiveSLEquiv A CS C hC l '' (A.short L : Set A.Primitive) := by
    ext b
    obtain ⟨a,rfl⟩ := (nativePrimitiveSLEquiv A CS C hC l).surjective b
    rw [(nativePrimitiveSLEquiv A CS C hC l).injective.mem_set_image]
    change Classes.length l.group (nativePrimitiveSLEquiv A CS C hC l a) ≤ L ↔ a ∈ A.short L
    rw [nativePrimitiveSLEquiv_length]
    exact (A.mem_short L a).symm
  rw [he]
  exact (A.short L).finite_toSet.image _

end WP.V5.Spectral.NativeSLPrimitiveProof
