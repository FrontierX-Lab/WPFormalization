import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedIdealOpen

/-! Taking inverse images of closed subschemes commutes with ideal products. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach

variable {S X Y Z T U W : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S} {f : Z ⟶ X} {g : Z ⟶ Y}
    {a : S ⟶ X} {b : S ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}

private theorem affine_le [IsAffine X] {I J : X.IdealSheafData} :
    I ≤ J ↔ I.ideal ⟨⊤, isAffineOpen_top _⟩ ≤ J.ideal ⟨⊤, isAffineOpen_top _⟩ :=
  ⟨fun h => h _, Scheme.IdealSheafData.le_of_isAffine⟩

theorem affine_comap [IsAffine X] [IsAffine Y] (I : Y.IdealSheafData) (u : X ⟶ Y) :
    (I.comap u).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.map u.appTop.hom (I.ideal ⟨⊤, isAffineOpen_top _⟩) := by
  apply eq_of_forall_ge_iff
  intro J
  let L := ofIdealTop (X := X) J
  have he : L.ideal ⟨⊤, isAffineOpen_top _⟩ = J := by simp [L]
  rw [← he, ← affine_le, ← le_map_iff_comap_le, affine_le, Ideal.map_le_iff_le_comap,
    ideal_map_of_isAffineHom]
  rfl

theorem affine_mul [IsAffine X] [IsAffine Y] (I J : Y.IdealSheafData) (u : X ⟶ Y) :
    (I * J).comap u = I.comap u * J.comap u := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [affine_comap, ideal_mul, Pi.mul_apply, ideal_mul, Pi.mul_apply,
    affine_comap, affine_comap, Ideal.map_mul]

theorem inverse_mul (I J : Y.IdealSheafData) (u : X ⟶ Y) :
    (I * J).comap u = I.comap u * J.comap u := by
  apply ext_open
  intro x
  obtain ⟨_, ⟨V,hV,rfl⟩,hxV,_⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (u x)) isOpen_univ
  obtain ⟨_, ⟨W,hW,rfl⟩,hxW,hWV : W ≤ u ⁻¹ᵁ V⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ u ⁻¹ᵁ V from hxV) (u ⁻¹ᵁ V).isOpen
  refine ⟨_, inferInstance, hW.fromSpec, inferInstance, by rw [hW.range_fromSpec]; exact hxW, ?_⟩
  let t := Spec.map (u.appLE V W hWV)
  have eq : hW.fromSpec ≫ u = t ≫ hV.fromSpec :=
    (IsAffineOpen.SpecMap_appLE_fromSpec u hV hW hWV).symm
  rw [open_mul _ _ hW.fromSpec, ← comap_comp, ← comap_comp, ← comap_comp, eq,
    comap_comp, comap_comp I, comap_comp J, open_mul, affine_mul]

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach
