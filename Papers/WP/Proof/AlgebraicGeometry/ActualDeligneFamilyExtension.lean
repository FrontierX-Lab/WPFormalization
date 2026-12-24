import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneHighFrames
import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePowerFrameChart

/-! Specialization along an affine chart of a family, with the canonical
identification of its iterated geometric fibre with the original fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {R : Type} [CommRing R] {a b d g k m n r s t l : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {T : Type} [CommRing T] {S : Scheme.{0}}
    (G : StableMarkedCurveFamily S g n) (p : pt R ⟶ S) (z : pt T ⟶ pt R)

def specialize :
    ringOf (cartesianStableFamily G p) →+* ringOf (cartesianStableFamily G (z ≫ p)) :=
  (forward (direct G p z).symm).comp (pull (cartesianStableFamily G p) z)

theorem specialize_scalar (c : R) :
    specialize G p z (algebraMap R (ringOf (cartesianStableFamily G p)) c) =
      algebraMap T (ringOf (cartesianStableFamily G (z ≫ p))) ((Spec.preimage z).hom c) := by
  rw [specialize, RingHom.comp_apply, pull_scalar, forward_commutes]

theorem specialize_low (b : PowerFrame G d r) (i : Fin r) :
    specialize G p z ((b.basis p).val i) = (b.basis (z ≫ p)).val i := by
  rw [specialize, RingHom.comp_apply, ← b.basis_transport, forward_trans,
    Iso.self_symm_id, forward_id]
  rfl

def globalBasis (b : PowerFrame F d r) : SectionBasis F d r :=
  (b.basis (𝟙 _)).move (cartesianStableFamilyIdentity.app F)

def pulledBasis (b : PowerFrame F d r) :
    SectionBasis (cartesianStableFamily F z) d r := by
  let h := PowerFrame.transfer (F := F) (G := F) z b (𝟙 _) (cartesianStableFamilyIdentity.app F)
    (globalBasis b)
  exact ⟨fun i => pull F z ((globalBasis b).val i),h.1,h.2⟩

theorem pulled_val (b : PowerFrame F d r) (i : Fin r) :
    (pulledBasis z b).val i = pull F z ((globalBasis b).val i) := rfl

def fibreBasis (b : PowerFrame (cartesianStableFamily G p) d r) :
    SectionBasis (cartesianStableFamily G (z ≫ p)) d r :=
  (pulledBasis z b).move (direct G p z).symm

theorem specialize_high (b : PowerFrame (cartesianStableFamily G p) d r) (i : Fin r) :
    specialize G p z ((globalBasis b).val i) = (fibreBasis G p z b).val i := by
  rw [specialize, RingHom.comp_apply, fibreBasis, SectionBasis.move_val, pulled_val]

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol
