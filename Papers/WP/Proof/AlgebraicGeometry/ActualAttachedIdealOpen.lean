import Papers.WP.Proof.AlgebraicGeometry.ActualValuedRationalCut

/-! Products of scheme ideals and local comparison on arbitrary open charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach

variable {S X Y Z T U W : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S} {f : Z ⟶ X} {g : Z ⟶ Y}
    {a : S ⟶ X} {b : S ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}

theorem open_inf (I J : Y.IdealSheafData) (u : X ⟶ Y) [IsOpenImmersion u] :
    (I ⊓ J).comap u = I.comap u ⊓ J.comap u := by
  apply Scheme.IdealSheafData.ext
  funext A
  simp only [ideal_inf, Pi.inf_apply, ideal_comap_of_isOpenImmersion]
  rfl

private theorem comap_mul_iso {A B : CommRingCat.{0}} (e : A ≅ B) (I J : Ideal A) :
    Ideal.comap e.inv.hom (I * J) = Ideal.comap e.inv.hom I * Ideal.comap e.inv.hom J := by
  let v := e.symm.commRingCatIsoToRingEquiv
  change Ideal.comap v (I * J) = Ideal.comap v I * Ideal.comap v J
  rw [← Ideal.map_symm, Ideal.map_mul, Ideal.map_symm, Ideal.map_symm]

theorem open_mul (I J : Y.IdealSheafData) (u : X ⟶ Y) [IsOpenImmersion u] :
    (I * J).comap u = I.comap u * J.comap u := by
  apply Scheme.IdealSheafData.ext
  funext A
  simp only [ideal_mul, Pi.mul_apply, ideal_comap_of_isOpenImmersion]
  exact comap_mul_iso _ _ _

theorem ext_open {I J : Y.IdealSheafData}
    (h : ∀ y : Y, ∃ (T : Scheme.{0}) (_ : IsAffine T) (u : T ⟶ Y) (_ : IsOpenImmersion u),
      y ∈ Set.range u ∧ I.comap u = J.comap u) : I = J := by
  choose T hT u hu hm hIJ using h
  let A (y : Y) : (T y).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let U (y : Y) : Y.affineOpens :=
    ⟨u y ''ᵁ (A y).1, (A y).2.image_of_isOpenImmersion _⟩
  apply ext_of_iSup_eq_top U
  · refine top_unique (fun y _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨y, ?_⟩)
    obtain ⟨z, hz⟩ := hm y
    exact ⟨z, Set.mem_univ z, hz⟩
  · intro y
    have e := congrArg (fun L : (T y).IdealSheafData => L.ideal (A y)) (hIJ y)
    rw [ideal_comap_of_isOpenImmersion, ideal_comap_of_isOpenImmersion] at e
    have sv := ((u y).appIso (A y)).symm.commRingCatIsoToRingEquiv.surjective
    exact (Ideal.map_comap_of_surjective ((u y).appIso (A y)).inv.hom sv (I.ideal (U y))).symm.trans
      ((congrArg (Ideal.map ((u y).appIso (A y)).inv.hom) e).trans
        (Ideal.map_comap_of_surjective _ sv (J.ideal (U y))))

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach
