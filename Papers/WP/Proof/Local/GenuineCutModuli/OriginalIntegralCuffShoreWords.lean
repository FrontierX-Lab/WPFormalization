import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMeasuredIntegralCuffAction

/-! Read the exact original right-shore conjugation from the native
integer twist words, including the original HNN stable letter. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 600000

open Set
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  {D : ReferencePants R P g}

local notation "Γ" => R.val

/-- Both original shores have their exact deck conjugation formulas
under the integral physical twist, also in the nonseparating case. -/
theorem nativeIntegralCuffWords_right (i : Fin (pantsDimension g n)) (m : ℤ)
    (f : MulAut (Deck Γ)) (h : NativeIntegralCuffWords (D := D) i m f)
    (v : componentStabilizer (D.axis i) (D.sides i).right) :
    f v.val = (D.axis i).deck^m * v.val * ((D.axis i).deck^m)⁻¹ := by
  obtain ⟨hL,hSides⟩ := h
  rcases hSides with hR | ⟨S,_,hS⟩
  · exact hR.2 v
  let s := S.stableLetter
  let u := s⁻¹*v.val*s
  let L := componentRegion (D.axis i) (D.sides i).left
  let B := componentRegion (D.axis i) (D.sides i).right
  have hImage : s • L = B := S.sideImage
  have hv : v.val • B = B := v.property
  have hU : u ∈ componentStabilizer (D.axis i) (D.sides i).left := by
    change (s⁻¹*v.val*s) • L = L
    rw [mul_smul,mul_smul,hImage,hv,←hImage,inv_smul_smul]
  have hu := hL ⟨u,hU⟩
  change f u = u at hu
  have hEq : v.val = s*u*s⁻¹ := by dsimp only [u]; group
  rw [hEq,map_mul,map_mul,map_inv,hu,show f s = (D.axis i).deck^m*s from hS]
  group

end WP.V5.BoundaryRelabelProposal
