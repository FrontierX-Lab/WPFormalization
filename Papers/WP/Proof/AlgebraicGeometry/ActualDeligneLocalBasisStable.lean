import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLocalPowerFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePowerFrameChart

/-! All bases in the stable degrees on local complex algebras survive arbitrary affine tests. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open ArbitraryLogarithmic

variable {R T D : Type} [CommRing R] [CommRing T] [CommRing D] {g n d : ℕ}

variable {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    {r : ℕ} (t : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))

theorem SectionBasis.stable [IsLocalRing R] [Algebra ℂ R]
    (hr : 2 < 2 * g + n) (hd : 2 ≤ d) (x : SectionBasis F d r) :
    GivesBasis (cartesianStableFamily F t) d (fun i => pull F t (x.val i)) := by
  obtain ⟨m,⟨w⟩⟩ := local_powerFrame F hr hd
  exact PowerFrame.transfer (F := F) (G := F) t w (𝟙 _) (cartesianStableFamilyIdentity.app F) x

end WP.AlgebraicGeometry.MarkedCurves.Deligne
