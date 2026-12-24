import Papers.WP.Proof.AlgebraicGeometry.ActualPencilChartOverlap
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalModuleFrameScalarChange
import Mathlib.AlgebraicGeometry.Gluing

/-! Readout and restriction of a morphism from one actual affine open to
another, with its action on the given section rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves.SocleCover

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift.ChartTransfer

variable {X Z : Scheme.{0}} {U W : X.Opens} {V T : Z.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (u : Γ(X, U) →+* Γ(Z, V))

def arrow : V.toScheme ⟶ X :=
  hV.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom u) ≫ hU.fromSpec

private theorem spec_res (hW : IsAffineOpen W) (h : W ≤ U) :
    Spec.map (CommRingCat.ofHom (res h)) ≫ hU.fromSpec = hW.fromSpec := by
  have he := hU.SpecMap_appLE_fromSpec (𝟙 X) hW h
  rw [Scheme.Hom.appLE, Scheme.Hom.id_app, Category.id_comp, Category.comp_id] at he
  exact he

theorem arrow_restrict (hW : IsAffineOpen W) (hT : IsAffineOpen T)
    (h : W ≤ U) (k : T ≤ V) (w : Γ(X, W) →+* Γ(Z, T))
    (he : w.comp (res h) = (res k).comp u) :
    Z.homOfLE k ≫ arrow hU hV u = arrow hW hT w := by
  have hc : Z.homOfLE k ≫ hV.isoSpec.hom =
      hT.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (res k)) := by
    apply (cancel_mono hV.fromSpec).mp
    rw [Category.assoc, Category.assoc, spec_res hV hT k, ← hV.isoSpec_inv_ι,
      ← hT.isoSpec_inv_ι, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, Z.homOfLE_ι]
  rw [arrow, arrow, ← Category.assoc, hc, Category.assoc, ← Spec.map_comp_assoc]
  have hu : CommRingCat.ofHom u ≫ CommRingCat.ofHom (res k) =
      CommRingCat.ofHom (res h) ≫ CommRingCat.ofHom w := by
    exact CommRingCat.hom_ext he.symm
  rw [hu, Spec.map_comp_assoc, spec_res hU hW h]

theorem arrow_ground {A : Type} [CommRing A] (q : X ⟶ Spec (CommRingCat.of A))
    (r : Z ⟶ Spec (CommRingCat.of A))
    (h : ∀ t, u (affineGroundConstants q U t) = affineGroundConstants r V t) :
    arrow hU hV u ≫ q = V.ι ≫ r := by
  have hc : affineGroundConstants q U ≫ CommRingCat.ofHom u = affineGroundConstants r V :=
    CommRingCat.hom_ext (RingHom.ext h)
  have hu : hU.fromSpec ≫ q = Spec.map (affineGroundConstants q U) := by
    rw [← ActualRelativeCanonicalModuleFrame.specPreimage_affineGroundConstants (p := q) hU,
      Spec.map_preimage]
  rw [arrow, Category.assoc, Category.assoc, hu, ← Spec.map_comp, hc,
    ← ActualRelativeCanonicalModuleFrame.specPreimage_affineGroundConstants (p := r) hV,
    Spec.map_preimage, ← hV.isoSpec_inv_ι, Category.assoc, Iso.hom_inv_id_assoc]

theorem arrow_read (i : Z ⟶ X) (h : V.ι ≫ i = arrow hU hV u) :
    ∃ l : V ≤ i ⁻¹ᵁ U, (i.appLE U V l).hom = u := by
  have hι : V ≤ i ⁻¹ᵁ U := by
    intro z hz
    let w : V.toScheme := ⟨z, hz⟩
    change (V.ι ≫ i) w ∈ U
    rw [h]
    apply hU.opensRange_fromSpec.le
    exact ⟨Spec.map (CommRingCat.ofHom u) (hV.isoSpec.hom w), rfl⟩
  refine ⟨hι, congrArg CommRingCat.Hom.hom ?_⟩
  change i.appLE U V hι = CommRingCat.ofHom u
  apply Spec.map_injective
  apply (cancel_mono hU.fromSpec).mp
  rw [hU.SpecMap_appLE_fromSpec i hV hι, ← hV.isoSpec_inv_ι, Category.assoc, h, arrow,
    Iso.inv_hom_id_assoc]

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.ChartTransfer
