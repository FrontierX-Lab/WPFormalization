import Papers.WP.Proof.Local.CoreSL.Stabilizer
import Papers.WP.Proof.Local.CoreSL.AxisToPSL

/-! Ordinary quotient and primitive-axis transport for a GIVEN coherent lift.
The action on every physical H2 representative is fixed pointwise. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CoreSL
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Stage1.CoherentLift
open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel
open PrimitiveAxisBridge

variable (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))

def quotientForward : OrbitSurface l.group → Representation.OrbitSurface Gamma :=
  OrbitSurface.descend l.group (projection Gamma) (by
    intro a z
    change projection Gamma ((a : SL(2,ℝ)) • z) = projection Gamma z
    rw [←lift_action (Deck Gamma) l a z]
    exact projection_smul Gamma (l.equivalence a) z)

@[simp] lemma quotientForward_projection (z : ℍ) :
    quotientForward Gamma l (OrbitSurface.projection l.group z)=projection Gamma z := rfl

lemma quotientForward_bijective : Function.Bijective (quotientForward Gamma l) := by
  constructor
  · intro x y hxy
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective l.group x
    obtain ⟨w,rfl⟩ := OrbitSurface.projection_surjective l.group y
    obtain ⟨a,ha⟩ := (projection_eq_iff Gamma z w).mp hxy
    change (a : PSL2) • z = w at ha
    apply (OrbitSurface.projection_eq_iff l.group z w).mpr
    refine ⟨l.equivalence.symm a,?_⟩
    change ((l.equivalence.symm a : l.group) : SL(2,ℝ)) • z = w
    rw [←lift_action (Deck Gamma) l (l.equivalence.symm a) z]
    simpa only [MulEquiv.apply_symm_apply] using ha
  · intro y
    obtain ⟨z,rfl⟩ := projection_surjective Gamma y
    exact ⟨OrbitSurface.projection l.group z,rfl⟩

def quotientEquiv : OrbitSurface l.group ≃ Representation.OrbitSurface Gamma :=
  Equiv.ofBijective _ (quotientForward_bijective Gamma l)

lemma quotientForward_continuous : Continuous (quotientForward Gamma l) :=
  (OrbitSurface.continuous_iff l.group _).mpr (continuous_projection Gamma)

lemma quotientEquiv_symm_continuous : Continuous (quotientEquiv Gamma l).symm := by
  apply (isOpenQuotientMap_projection Gamma).isQuotientMap.continuous_iff.mpr
  have he : (quotientEquiv Gamma l).symm ∘ projection Gamma = OrbitSurface.projection l.group := by
    funext z
    apply (quotientEquiv Gamma l).injective
    exact (quotientEquiv Gamma l).apply_symm_apply (projection Gamma z)
  rw [he]
  exact OrbitSurface.continuous_projection l.group

def quotientHomeomorph : OrbitSurface l.group ≃ₜ Representation.OrbitSurface Gamma where
  toEquiv := quotientEquiv Gamma l
  continuous_toFun := quotientForward_continuous Gamma l
  continuous_invFun := quotientEquiv_symm_continuous Gamma l

@[simp] lemma quotientHomeomorph_projection (z : ℍ) :
    quotientHomeomorph Gamma l (OrbitSurface.projection l.group z)=projection Gamma z := rfl

variable [IsCancelSMul l.group ℍ]

@[simp] lemma axisToPSL_trace (r : PrimitiveAxis (DeckGroup l.group) univ) :
    quotientHomeomorph Gamma l '' (OrbitSurface.projection l.group '' range r.axis) =
      pslAxisTrace Gamma (axisToPSL Gamma l r) := by
  rw [Set.image_image]
  rfl

end WP.V5.Local.CoreSL
