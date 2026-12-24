import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSpecialization
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilReconstruction

/-! Pulling back the universal multiplication to the point of a frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open MvPolynomial

variable {ι : Type} {d : ι → ℕ} {R S : Type} [CommRing R] [CommRing S]

namespace Table

variable [Fintype ι] [DecidableEq ι] {o : ι} [Algebra ℂ R]

abbrev Fibre (p : Coord d o →ₐ[ℂ] R) :=
  Carrier (universal_good d o) (MvPolynomial.map p.toRingHom)

end Table

variable {o : ι} {K : Type} [Field K]
    {A : Type} [CommRing A] [Algebra K A] {G : ℕ → Submodule K A}
    {s t : A}
namespace Frame

variable (B : Frame K G s t d o)


open Table
variable [GradedAlgebra G] [Fintype ι] [DecidableEq ι]

local notation "P" => MvPolynomial Bool K
local notation "E" => (evalPair (K := K) s t)
local notation "D" => Carrier B.good (RingHom.id P)
local notation "π" => Carrier.coordinates B.good (RingHom.id P)

theorem recover_scalar (p : P) : B.recover (algebraMap P D p) = E p := by
  have h := B.recover_single o p
  rw [← Carrier.coord_scalar B.good (RingHom.id P) p, LinearEquiv.symm_apply_apply,
    B.unit, mul_one] at h
  exact h

variable [Algebra ℂ K]

def atPoint : Fibre B.point ≃ₐ[P] D :=
  Carrier.specialize _ _ _ _ fun i j k => by
    change MvPolynomial.map B.point.toRingHom (entry (universal d o) i j k) =
      (RingHom.id P) (entry B.table i j k)
    rw [entry_map, RingHom.id_apply]
    have h : (⇑B.point.toRingHom ∘ universal d o) = B.table := funext B.point_apply
    rw [h]

def fibreEquiv : Fibre B.point ≃+* A :=
  B.atPoint.toRingEquiv.trans B.ringEquiv

theorem fibreEquiv_scalar (p : P) :
    B.fibreEquiv (algebraMap P (Fibre B.point) p) = E p := by
  change B.recover (B.atPoint (algebraMap P (Fibre B.point) p)) = _
  rw [B.atPoint.commutes, B.recover_scalar]

theorem fibreEquiv_C (x : K) :
    B.fibreEquiv (algebraMap P (Fibre B.point) (C x)) = algebraMap K A x := by
  rw [B.fibreEquiv_scalar, evalPair, aeval_C]

theorem fibreEquiv_X (i : Bool) :
    B.fibreEquiv (algebraMap P (Fibre B.point) (X i)) = if i then t else s := by
  rw [B.fibreEquiv_scalar, evalPair, aeval_X]

end Frame

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
