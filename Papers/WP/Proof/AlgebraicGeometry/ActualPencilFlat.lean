import Papers.WP.Proof.AlgebraicGeometry.ActualPencilAffineBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalModuleFrameScalarChange

/-! The affine monomial bases imply flatness of the actual projection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Module
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift

variable {X : Scheme.{0}} {A ι : Type} [CommRing A] {q : X ⟶ Spec (CommRingCat.of A)}

theorem ChartBasis.flat {U : X.Opens} {g : Γ(X, U)} {x : ι → Γ(X, U)}
    (B : ChartBasis q g x) (h : IsAffineOpen U) : Flat (U.ι ≫ q) := by
  let _ : Algebra A Γ(X, U) := (affineGroundConstants q U).hom.toAlgebra
  obtain ⟨b, _⟩ := B
  let _ := Module.Free.of_basis b
  have hs : h.fromSpec ≫ q = Spec.map (affineGroundConstants q U) := by
    rw [← ActualRelativeCanonicalModuleFrame.specPreimage_affineGroundConstants (p := q) h,
      Spec.map_preimage]
  have hf : (affineGroundConstants q U).hom.Flat :=
    RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat A Γ(X, U))
  let _ : Flat (Spec.map (affineGroundConstants q U)) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mpr hf
  rw [show U.ι = h.isoSpec.hom ≫ h.fromSpec by
    rw [← h.isoSpec_inv_ι, Iso.hom_inv_id_assoc], Category.assoc, hs]
  infer_instance

theorem AffineFrame.flat {C : Coordinates X} {d : ι → ℕ} {o : ι}
    (B : AffineFrame q C d o) : Flat q := by
  let D : Bool → X.Opens | false => C.U | true => C.V
  have hD : iSup D = ⊤ := by simpa only [iSup_bool_eq, D, sup_comm] using C.cover
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @Flat) (f := q) D hD
  rintro (_ | _)
  · exact B.basisU.flat C.affineU
  · exact B.basisV.flat C.affineV

end WP.AlgebraicGeometry.MarkedCurves.PencilLift
