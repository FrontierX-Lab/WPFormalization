import Papers.WP.Proof.AlgebraicGeometry.ActualPinchCompletionBranchChange
import Papers.WP.Proof.AlgebraicGeometry.ActualFlatNodeNormalizationResidue

/-! The original affine node maps to the split branch model by the actual chosen
parameters on both retained normalized branches. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial WP.Geometry.NodeAlgebra WP.Geometry.NodeBranchFinite

namespace WP.AlgebraicGeometry

variable {K B D : Type} [Field K] [CommRing B] [CommRing D] [Algebra K B] [Algebra K D]
  (f : B →ₐ[K] K) (g : D →ₐ[K] K)

/-- The retained branch residues on the actual split product. -/
abbrev actualSplitPinchLeft : B × D →ₐ[K] K := f.comp (AlgHom.fst K B D)

abbrev actualSplitPinchRight : B × D →ₐ[K] K := g.comp (AlgHom.snd K B D)

private abbrev p₀ := (atOrigin K).comp (AlgHom.fst K K[X] K[X])
private abbrev p₁ := (atOrigin K).comp (AlgHom.snd K K[X] K[X])

/-- The actual split node coordinate ring is its two polynomial branches
with equal original origin residues. -/
def actualSplitNodePinchCoordinates (K : Type) [Field K] :
    CoordinateRing K ≃ₐ[K] (p₀ (K := K)).equalizer (p₁ (K := K)) := coordinateEquiv K

/-- Each original polynomial branch is evaluated at its prescribed normalized local parameter. -/
def actualSplitPinchParameterMap (u : B) (v : D) : K[X] × K[X] →ₐ[K] B × D :=
  ((aeval u).comp (AlgHom.fst K K[X] K[X])).prod
    ((aeval v).comp (AlgHom.snd K K[X] K[X]))

private theorem left_parameter_residue (u : B) (v : D) (hu : f u = 0) :
    (actualSplitPinchLeft (D := D) f).comp (actualSplitPinchParameterMap (K := K) u v) = p₀ := by
  ext p
  change f (aeval u p.1) = (atOrigin K) p.1
  rw [← aeval_algHom_apply f u p.1, hu, ← coeff_zero_eq_aeval_zero, atOrigin_apply]

private theorem right_parameter_residue (u : B) (v : D) (hv : g v = 0) :
    (actualSplitPinchRight (B := B) g).comp (actualSplitPinchParameterMap (K := K) u v) = p₁ := by
  ext p
  change g (aeval v p.2) = (atOrigin K) p.2
  rw [← aeval_algHom_apply g v p.2, hv, ← coeff_zero_eq_aeval_zero, atOrigin_apply]

/-- The genuine nodal coordinate map into the split pinching sends the two original
polynomial branch parameters to the actual parameters. -/
def actualSplitNodeToPinch (u : B) (v : D) (hu : f u = 0) (hv : g v = 0) :
    CoordinateRing K →ₐ[K] (actualSplitPinchLeft (D := D) f).equalizer
      (actualSplitPinchRight (B := B) g) := by
  let j := ((actualSplitPinchParameterMap (K := K) u v).comp
    ((p₀ (K := K)).equalizer (p₁ (K := K))).val).codRestrict
      ((actualSplitPinchLeft (D := D) f).equalizer (actualSplitPinchRight (B := B) g)) (by
      intro a
      have h₀ := congrArg (fun m : K[X] × K[X] →ₐ[K] K => m a.val)
        (left_parameter_residue f u v hu)
      have h₁ := congrArg (fun m : K[X] × K[X] →ₐ[K] K => m a.val)
        (right_parameter_residue g u v hv)
      exact h₀.trans (a.property.trans h₁.symm))
  exact j.comp (actualSplitNodePinchCoordinates K).toAlgHom

end WP.AlgebraicGeometry
