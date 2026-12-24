import Mathlib.FieldTheory.SeparableDegree
import Papers.WP.Proof.AlgebraicGeometry.RelativePrimePointEtaleLift

/-! An actual scheme admits an étale neighborhood carrying a prescribed finite separable residue extension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace WP.AlgebraicGeometry

/-- The prescribed finite separable field extension is the actual Cartesian residue fibre of an étale neighborhood of the original scheme point. -/
theorem finiteSeparableSchemeResidueEtaleLift {S : Scheme.{u}} (s : S) (L : Type u) [Field L]
    [Algebra (S.residueField s) L] [FiniteDimensional (S.residueField s) L]
    [Algebra.IsSeparable (S.residueField s) L] :
    ∃ (V : Scheme.{u}) (j : V ⟶ S) (r : Spec (CommRingCat.of L) ⟶ V),
      Etale j ∧ IsPullback r (Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s) L)))
        j (S.fromSpecResidueField s) := by
  obtain ⟨W, hW, hsW, _⟩ := exists_isAffineOpen_mem_and_subset (show s ∈ (⊤ : S.Opens) from trivial)
  let : IsAffine W.toScheme := hW
  let A := Scheme.Γ.obj (Opposite.op W.toScheme)
  let cover : Spec A ⟶ S := W.toScheme.isoSpec.inv ≫ W.ι
  let p : Spec A := W.toScheme.isoSpec.hom ⟨s, hsW⟩
  have hp : cover p = s := by
    change W.ι (W.toScheme.isoSpec.inv (W.toScheme.isoSpec.hom ⟨s, hsW⟩)) = s
    have h := congrArg (fun m : W.toScheme ⟶ W.toScheme => m ⟨s, hsW⟩) W.toScheme.isoSpec.hom_inv_id
    exact (congrArg W.ι (by simpa only [Scheme.Hom.comp_apply] using h)).trans rfl
  let : IsOpenImmersion cover := inferInstanceAs (IsOpenImmersion (W.toScheme.isoSpec.inv ≫ W.ι))
  let κ := S.residueField s
  let κ' := p.asIdeal.ResidueField
  let aiso := Scheme.Spec.residueFieldIso A p
  let oiso := asIso (cover.residueFieldMap p)
  let piso := S.residueFieldCongr hp
  let e : κ ≅ CommRingCat.of κ' := piso.symm ≪≫ oiso ≪≫ aiso
  let δ : Spec (CommRingCat.of κ') ⟶ Spec A := Spec.map (CommRingCat.ofHom (algebraMap A κ'))
  let z := Spec.map e.hom
  have hOpen : Spec.map oiso.inv ≫ ((Spec A).fromSpecResidueField p ≫ cover) =
      S.fromSpecResidueField (cover p) := by
    rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField cover p, ← Category.assoc, ← Spec.map_comp]
    change Spec.map (oiso.hom ≫ oiso.inv) ≫ S.fromSpecResidueField (cover p) = _
    simp
  have hRes : Spec.map e.inv ≫ δ ≫ cover = S.fromSpecResidueField s := by
    simp only [e, Iso.trans_inv, Iso.symm_inv, Spec.map_comp, Category.assoc]
    rw [show Spec.map aiso.inv ≫ δ ≫ cover = (Spec A).fromSpecResidueField p ≫ cover from
      Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField_assoc A p cover]
    rw [hOpen]
    exact Scheme.residueFieldCongr_fromSpecResidueField hp
  have hz : z ≫ S.fromSpecResidueField s = δ ≫ cover := by
    rw [← hRes, ← Category.assoc]
    change (Spec.map e.hom ≫ Spec.map e.inv) ≫ δ ≫ cover = _
    rw [← Spec.map_comp, e.inv_hom_id, Spec.map_id, Category.id_comp]
  have hBot : IsPullback δ z cover (S.fromSpecResidueField s) :=
    (IsPullback.of_horiz_isIso_mono (fst := z) (g := cover) ⟨hz⟩).flip
  let : Algebra κ' κ := e.inv.hom.toAlgebra
  let : Algebra κ' L := ((algebraMap κ L).comp e.inv.hom).toAlgebra
  let : IsScalarTower κ' κ L := IsScalarTower.of_algebraMap_eq' rfl
  have he : Function.Surjective (algebraMap κ' κ) := (e.symm.commRingCatIsoToRingEquiv).surjective
  let : Module.Finite κ' κ := Module.Finite.of_surjective (Algebra.ofId κ' κ).toLinearMap he
  let : Algebra.IsSeparable κ' κ := ⟨fun x => by obtain ⟨a, rfl⟩ := he x; exact isSeparable_algebraMap a⟩
  let : Module.Finite κ' L := Module.Finite.trans κ L
  let : Algebra.IsSeparable κ' L := Algebra.IsSeparable.trans κ' κ L
  obtain ⟨r, Q, i, ht, hTop⟩ := finiteSeparablePrimeFieldPointEtaleLift p.asIdeal L
  let j := Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away r.val) Q.Ring)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away r.val)))
  let : Etale j := ht
  have hfield : Spec.map (CommRingCat.ofHom (algebraMap κ' L)) ≫ z =
      Spec.map (CommRingCat.ofHom (algebraMap κ L)) := by
    rw [show z = Spec.map e.hom from rfl, ← Spec.map_comp]
    apply congrArg Spec.map
    change e.hom ≫ e.inv ≫ CommRingCat.ofHom (algebraMap κ L) = _
    rw [e.hom_inv_id_assoc]
  refine ⟨Spec (CommRingCat.of Q.Ring), j ≫ cover, i, inferInstanceAs (Etale (j ≫ cover)), ?_⟩
  have h := hTop.paste_vert hBot
  rw [hfield] at h
  exact h

end WP.AlgebraicGeometry
