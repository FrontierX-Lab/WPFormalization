import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealPureIdentification
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCuspPotential
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealGeometricPsiSymmetry
import Papers.WP.Proof.External.Classical.ActualSignedForgetfulPairings

/-! Identification with the original signed pairing on all integer lists.
No value of the cohomology family off the stable range enters the comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.External

variable (D : ∀ g n, DMClasses.{0} g n)

/-- Match the carrier, the classes and the integral simultaneously on stable fibres. -/
def OnJointAtlas : Prop :=
  ∀ g n (hs : 2 < 2 * g + n), ∃ (w : FormTwo hs) (h : CuspLaw hs w),
    D g n = classesFromCusp hs w h

variable (H : OnJointAtlas D)

include H in
theorem mixed_identity (m : ℕ) (d : Fin n → ℕ) :
    mixedIntegral (D g n) m d = actualMixed hr m d := by
  obtain ⟨w, h, e⟩ := H g n hr
  rw [e, classesFromCusp_mixed]

include H in
theorem signed_identity : TopPairing.geometricPsi D = geometricPsi := by
  funext g d
  by_cases hv : ¬ WP.Stable g d.length ∨ (∃ k ∈ d, k < 0) ∨
      d.sum ≠ 3 * (g : ℤ) - 3 + d.length
  · rw [TopPairing.geometricPsi_vanish_of_pairing D g d hv, geometricPsi_vanish g d hv]
  push Not at hv
  obtain ⟨hs,hn,_⟩ := hv
  rw [TopPairing.geometricPsi_of_nonneg D g d hs hn, geometricPsi_eq g d hs hn,
    ← mixed_identity hs D H, mixedIntegral, pow_zero, one_mul]
  rfl

include H in
theorem signed_symmetry (g : ℕ) (d e : List ℤ) (hd : d.Perm e) :
    TopPairing.geometricPsi D g d = TopPairing.geometricPsi D g e := by
  rw [signed_identity D H]
  exact geometricPsi_symmetry g d e hd

include H in
theorem pure_from_joint (P : WP.PsiTheory) (hp : P.psi = geometricPsi) (d : Fin n → ℕ)
    (hs : WP.Stable g n) :
    (D g n).integral (∏ i, (D g n).psi i ^ d i) = WP.pure P g (List.ofFn d) := by
  rw [WP.pure, hp, geometricPsi_ofFn hs, ← mixed_identity hs D H,
    mixedIntegral, pow_zero, one_mul]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
