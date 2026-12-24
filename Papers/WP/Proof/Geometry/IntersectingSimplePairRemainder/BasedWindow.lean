import Papers.WP.Proof.Geometry.IntersectingSimplePairRemainder.Grid
import Papers.WP.Proof.Local.Joint.SourceSurface
import Papers.WP.Proof.Local.RootWindow.Primitive
import Papers.WP.Proof.Local.UniformPrimitive.CanonicalBridge
import Papers.WP.Proof.Local.FunnelConfinement.Frame

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical UpperHalfPlane MatrixGroups
universe u v
namespace WP.V5.Stage1.IntersectingPairs
open Set WP.External.HyperbolicPacking WP.Critical.PrimitivePacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.TupleIntegral

/-- The ACTUAL frame based at the fixed covering lift of p. -/
def pointFrame (S : QuotientSurface.{u}) (p : S.Point) : PSL2 :=
  QuotientGroup.mk (UpperHalfPlane.toSL2R (surfaceLift S p))

lemma pointFrame_root (S : QuotientSurface.{u}) (p : S.Point) :
    pointFrame S p • UpperHalfPlane.I=surfaceLift S p := by
  exact UpperHalfPlane.toSL2R_smul_I _

/-- Read the ORIGINAL deck element at that actual point frame. -/
def wordCode (S : QuotientSurface.{u}) (p : S.Point) (η : S.Γ) : PSL2 :=
  (pointFrame S p)⁻¹*((sourceDeckEquiv S).symm η : PSL2)*pointFrame S p

lemma wordCode_injective (S : QuotientSurface.{u}) (p : S.Point) :
    Function.Injective (wordCode S p) := by
  intro a b he
  apply (sourceDeckEquiv S).symm.injective
  apply Subtype.ext
  exact (MulAut.conj (pointFrame S p)⁻¹).injective (by
    simpa only [MulAut.conj_apply,inv_inv,wordCode] using he)

/-- Actual based representatives retain ambient primitivity and are not1. -/
lemma basedRep_primitive {S : QuotientSurface.{u}} (C : PrimitiveGeometry.{u,v} S)
    (γ : C.Primitive) (η : S.Γ) (hη : BasedRep C γ η) :
    η≠1 ∧ primitiveElement S.Γ η := by
  obtain ⟨b,rfl⟩ := hη
  constructor
  · intro he
    have hd : (C.representative γ).deck=1 := by
      have hh := congrArg (fun e : S.Γ => b⁻¹*e*b) he
      simpa only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one,one_mul] using hh
    have hp := axis_period_displacement (C.representative γ) 0
    simp only [hd,OneMemClass.coe_one] at hp
    change dist ((C.representative γ).axis 0) ((C.representative γ).axis 0)=_ at hp
    rw [dist_self] at hp
    linarith [(C.representative γ).period_pos]
  · intro a m hm he
    apply (C.representative γ).primitive (b⁻¹*a*b) m hm
    have hh := congrArg (MulAut.conj b⁻¹) he
    simpa only [map_pow,MulAut.conj_apply,inv_inv,mul_assoc,inv_mul_cancel_left,
      inv_mul_cancel,mul_one] using hh

lemma sourceDeck_primitive {S : QuotientSurface.{u}} (η : S.Γ)
    (hne : η≠1) (hp : primitiveElement S.Γ η) :
    IsPrimitiveIn (sourceDeck S) ((sourceDeckEquiv S).symm η : PSL2) := by
  let a := (sourceDeckEquiv S).symm η
  refine ⟨a.property,?_,?_⟩
  · intro he
    have hh : a=1 := Subtype.ext he
    apply hne
    apply (sourceDeckEquiv S).symm.injective
    simpa only [map_one] using hh
  · intro b hb m hm he
    apply hp (sourceDeckEquiv S ⟨b,hb⟩) m hm
    have hh : (⟨b,hb⟩ : sourceDeck S)^m=a := Subtype.ext he
    have hh' := congrArg (sourceDeckEquiv S) hh
    simpa only [map_pow,MulEquiv.apply_symm_apply,a] using hh'

/-- The actual primitive code lies in the source's literal closed PSL
window. No geodesic class is assigned a desired short displacement. -/
lemma wordCode_mem_window {S : QuotientSurface.{u}} (reg : DeckRegularity S)
    (C : PrimitiveGeometry.{u,v} S) (γ : C.Primitive) (p : S.Point) (η : S.Γ)
    (hη : BasedRep C γ η) (R : ℝ)
    (hmove : dist (surfaceLift S p) (η.val (surfaceLift S p))≤R) :
    wordCode S p η∈primitiveWindow (frameDeck (sourceGroup S reg) (pointFrame S p)) R := by
  have hp := basedRep_primitive C γ η hη
  have hs := sourceDeck_primitive η hp.1 hp.2
  have he : pointFrame S p*wordCode S p η*(pointFrame S p)⁻¹=
      ((sourceDeckEquiv S).symm η : PSL2) := by
    unfold wordCode
    group
  constructor
  · apply (RootWindow.primitive_comap_equiv (sourceDeck S)
      (MulAut.conj (pointFrame S p)) (wordCode S p η)).mpr
    change IsPrimitiveIn (sourceDeck S) (pointFrame S p*wordCode S p η*(pointFrame S p)⁻¹)
    rwa [he]
  · change displacement (wordCode S p η)≤R
    rw [show wordCode S p η=(pointFrame S p)⁻¹*
      ((sourceDeckEquiv S).symm η : PSL2)*pointFrame S p from rfl,
      ←WP.V5.Local.FunnelConfinement.displacement_frame_basepoint,pointFrame_root]
    rw [←sourceDeckEquiv_action S ((sourceDeckEquiv S).symm η),MulEquiv.apply_symm_apply]
    exact hmove

end WP.V5.Stage1.IntersectingPairs
