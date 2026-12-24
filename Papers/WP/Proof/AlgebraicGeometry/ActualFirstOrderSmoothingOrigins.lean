import Papers.WP.Proof.AlgebraicGeometry.ActualFirstOrderSmoothingAffine
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleAlgebraicallyClosedPointLift

/-! First-order smoothing with a prescribed singular point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry WP.Geometry.Prestable WP.AlgebraicGeometry.UniversalSmoothing
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.SocleLift.Smoothing

open PencilSlice.AffineLift NodeTensor

variable {A B E D K : Type} [CommRing A] [CommRing B] [CommRing D] [CommRing E] [Field K]
    {X Y Z : Scheme.{0}}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K

abbrev left (e : A) := Ideal.Quotient.mk (equationIdeal A e) (NodeAlgebra.innerX A)
abbrev right (e : A) := Ideal.Quotient.mk (equationIdeal A e) (NodeAlgebra.outerY A)

def special : CoordinateRing K (0 : K) ≃ₐ[K] NodeAlgebra.CoordinateRing K :=
  Ideal.quotientEquivAlgOfEq K (by simp [equationIdeal, equation, NodeAlgebra.nodeIdeal])

theorem original_ground :
    sp (special (K := K)).toRingHom ≫ Spec.algebraMap K (CoordinateRing K 0) = nodeGround K := by
  rw [sp,Spec.algebraMap,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (fun z => special.commutes z)

theorem origin_zero (f : CoordinateRing K (0 : K) →+* K)
    (h : sp f o = sp special.toRingHom (nodeOrigin K)) :
    f (left (0 : K)) = 0 ∧ f (right (0 : K)) = 0 := by
  have h' (t : CoordinateRing K (0 : K)) (ht : NodeAlgebra.nodeResidue K (special t) = 0) :
      f t = 0 := by
    have ht' : t ∈ (sp f o).asIdeal := h.symm ▸
      (show t ∈ (sp special.toRingHom (nodeOrigin K)).asIdeal from ht)
    change f t ∈ IsLocalRing.maximalIdeal K at ht'
    rwa [IsLocalRing.maximalIdeal_eq_bot,Ideal.mem_bot] at ht'
  exact ⟨h' _ (NodeAlgebra.nodeResidue_xClass K), h' _ (NodeAlgebra.nodeResidue_yClass K)⟩

theorem vanishes {e : A} (ρ : A →+* K) (he : ρ e = 0)
    (w : k ⟶ Spec (CommRingCat.of (CoordinateRing K 0)))
    (hw : w o = sp special.toRingHom (nodeOrigin K))
    (f : CoordinateRing A e →+* K)
    (hf : sp f = w ≫ sp (coefficientChangeAt ρ e 0 he)) :
    f (left e) = 0 ∧ f (right e) = 0 := by
  obtain ⟨a,rfl⟩ := Spec.map_surjective w
  have ht := origin_zero a.hom hw
  have hh : f = a.hom.comp (coefficientChangeAt ρ e 0 he) := by
    apply PencilSlice.sp_inj
    rw [PencilSlice.sp_comp]
    exact hf
  rw [hh,RingHom.comp_apply,RingHom.comp_apply]
  rw [show coefficientChangeAt ρ e 0 he (left e) = left (0 : K) from coefficientChangeAt_x ..,
    show coefficientChangeAt ρ e 0 he (right e) = right (0 : K) from coefficientChangeAt_y ..]
  exact ht

end WP.AlgebraicGeometry.MarkedCurves.SocleLift.Smoothing
