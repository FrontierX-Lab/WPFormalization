import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedFlatLocal

/-! Flatness on arbitrary affine bases by descent from pointwise localizations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach.Gluing

variable {S X Y Z : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S}
    {a : S ⟶ X} {b : S ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z} {r : Z ⟶ S}

open Cutting

theorem covers_base (D : Gluing p q a b r i j) : Set.range i ∪ Set.range j = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  let y := S.fromSpecResidueField (r z)
  obtain ⟨v,hv,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := r) (g := y) z
    (IsLocalRing.closedPoint _) (Scheme.fromSpecResidueField_apply _ _).symm
  have h : v ∈ Set.range (fibreMap y i D.over_i) ∪ Set.range (fibreMap y j D.over_j) := by
    rw [(D.change y).covers]
    exact Set.mem_univ _
  rcases h with ⟨x,rfl⟩|⟨x,rfl⟩
  · left
    rw [← Scheme.Hom.comp_apply,fibreMap_fst,Scheme.Hom.comp_apply] at hv
    exact ⟨_,hv⟩
  · right
    rw [← Scheme.Hom.comp_apply,fibreMap_fst,Scheme.Hom.comp_apply] at hv
    exact ⟨_,hv⟩

local notation:max "pt " R:max => Spec (CommRingCat.of R)

variable {R : Type} [CommRing R] {p : X ⟶ pt R} {q : Y ⟶ pt R}
    {a : pt R ⟶ X} {b : pt R ⟶ Y} {r : Z ⟶ pt R}

theorem affine_flat [Flat p] [Flat q] (D : Gluing p q a b r i j) : Flat r := by
  apply actualFlat_of_pointwiseFlatCharts
  intro z
  let k := IsLocalRing.ResidueField ((pt R).presheaf.stalk (r z))
  let y : pt k ⟶ pt R := (pt R).fromSpecResidueField (r z)
  obtain ⟨φ,hφ⟩ := Spec.map_surjective y
  let m := RingHom.ker φ.hom
  let _ : m.IsPrime := RingHom.ker_isPrime φ.hom
  let A := Localization.AtPrime m
  let t := Spec.algebraMap R A
  have hUnit (x : m.primeCompl) : IsUnit (φ.hom x.val) := by
    exact isUnit_iff_ne_zero.mpr x.property
  let u := Spec.map (CommRingCat.ofHom (IsLocalization.lift (S := A) hUnit))
  have hu : u ≫ t = y := by
    rw [← Spec.map_comp,← hφ]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (IsLocalization.lift_comp hUnit)
  obtain ⟨v,hv,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := r) (g := t) z
    (u (IsLocalRing.closedPoint k)) (by rw [← Scheme.Hom.comp_apply,hu]
                                        exact (Scheme.fromSpecResidueField_apply _ _).symm)
  let _ : Flat t := by
    apply Flat.SpecMap_iff.mpr
    change (algebraMap R A).Flat
    rw [RingHom.flat_algebraMap_iff]
    infer_instance
  let _ : Flat (pullback.snd r t) := (D.change t).local_flat
  exact ⟨_,pullback.fst r t,v,hv,inferInstance, by rw [pullback.condition]; infer_instance⟩

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach.Gluing
