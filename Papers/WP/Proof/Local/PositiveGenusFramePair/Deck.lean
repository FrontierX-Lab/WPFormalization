import Papers.WP.Proof.Local.TupleIntegral.FrameConfiguration
import Papers.WP.Proof.Geometry.CoherentSL.Lift

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.FramePair
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Stage1.CoherentLift

/-- Actual inverse conjugation on the full original framed subgroup. -/
theorem frameInto_surjective (Gamma : SurfaceGroup) (x : PSL2) :
    Function.Surjective (frameInto Gamma x) := by
  intro a
  refine ⟨⟨x⁻¹*(a:PSL2)*x,?_⟩,?_⟩
  · change x*(x⁻¹*(a:PSL2)*x)*x⁻¹∈Gamma.val.group
    have he : x*(x⁻¹*(a:PSL2)*x)*x⁻¹=(a:PSL2):=by group
    rw [he]
    exact a.property
  · apply Subtype.ext
    change x*(x⁻¹*(a:PSL2)*x)*x⁻¹=(a:PSL2)
    group

def frameDeckEquiv (Gamma : SurfaceGroup) (x : PSL2) :
    Deck (reframedSurface Gamma x)≃*Deck Gamma :=
  MulEquiv.ofBijective (frameInto Gamma x) ⟨frameInto_injective Gamma x,frameInto_surjective Gamma x⟩

@[simp] theorem frameDeckEquiv_coe (Gamma : SurfaceGroup) (x : PSL2)
    (a : Deck (reframedSurface Gamma x)) :
    (frameDeckEquiv Gamma x a:PSL2)=x*(a:PSL2)*x⁻¹:=rfl

end WP.V5.Local.FramePair
