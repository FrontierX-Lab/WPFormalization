import Papers.WP.Proof.AlgebraicGeometry.NodalConicLaurentOverlapCoordinates

/-! Two finite Laurent differences corrected by one genuine nodal-ring section. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Polynomial
namespace WP.AlgebraicGeometry.NodalH1
open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open ProjectiveH1
open scoped WP.Geometry.ProjectiveZeroFiber
variable (K : Type u) [Field K]

/-- The negative-degree correction has zero constant; the independent infinity
polynomial absorbs the constant. This follows from the actual finite Laurent split. -/
theorem exists_laurent_difference_zero_constant (z : LaurentPolynomial K) :
    ∃ a b : Polynomial K, a.coeff 0 = 0 ∧
      b.toLaurent - LaurentPolynomial.invert a.toLaurent = z := by
  obtain ⟨a, b, hab⟩ := exists_laurent_difference z
  refine ⟨a - C (a.coeff 0), b - C (a.coeff 0), ?_, ?_⟩
  · simp only [coeff_sub, coeff_C_zero, sub_self]
  · rw [map_sub, map_sub, map_sub, Polynomial.toLaurent_C, LaurentPolynomial.invert_C]
    calc
      _ = b.toLaurent - LaurentPolynomial.invert a.toLaurent := by abel
      _ = z := hab

/-- Both corrections belong to the ORIGINAL fibre-product branch algebra, so their
zero constants genuinely permit a SINGLE node-ring correction. -/
theorem exists_simultaneous_laurent_difference (z : Bool → LaurentPolynomial K) :
    ∃ r : NodeAlgebra.CoordinateRing K, ∃ b : Bool → Polynomial K,
      ∀ d : Bool, (b d).toLaurent - nodeLaurent K d r = z d := by
  classical
  choose a b ha hab using fun d => exists_laurent_difference_zero_constant K (z d)
  let p : NodeAlgebra.branchAlgebra K := ⟨(a false, a true), by
    rw [NodeAlgebra.mem_branchAlgebra, ha false, ha true]⟩
  let r := (NodeAlgebra.coordinateEquiv K).symm p
  have hbranch (d : Bool) : selectedBranch K d r = a d := by
    cases d
    · change (NodeAlgebra.coordinateEquiv K r).val.1 = a false
      rw [AlgEquiv.apply_symm_apply]
    · change (NodeAlgebra.coordinateEquiv K r).val.2 = a true
      rw [AlgEquiv.apply_symm_apply]
  refine ⟨r, b, ?_⟩
  intro d
  change (b d).toLaurent - lineLaurentPolynomial K false (selectedBranch K d r) = _
  rw [hbranch, lineLaurent_negative, lineLaurent_positive]
  exact hab d

def overlapSectionsIso (d : Bool) (W : (ProjectiveNode.conic K).Opens)
    (hW : W = (conicOverlap K d).opensRange) :
    Γ(ProjectiveNode.conic K, W) ≅ CommRingCat.of (LaurentPolynomial K) :=
  eqToIso (congrArg (fun U => (ProjectiveNode.conic K).presheaf.obj (op U)) hW) ≪≫
    affineImageSectionsIso (conicOverlap K d)

/-- The simultaneous difference is on the TRUE image opens, with every original
restriction map, rather than a new Cech quotient. -/
theorem conic_section_differences
    (W : Bool → (ProjectiveNode.conic K).Opens)
    (hr : ∀ d, W d = (conicOverlap K d).opensRange)
    (hI : ∀ d, W d ≤ (infinityChart K d).opensRange)
    (hZ : ∀ d, W d ≤ (nodeChart K).opensRange)
    (c : ∀ d, Γ(ProjectiveNode.conic K, W d)) :
    ∃ aZ : Γ(ProjectiveNode.conic K, (nodeChart K).opensRange),
    ∃ aI : ∀ d, Γ(ProjectiveNode.conic K, (infinityChart K d).opensRange),
      ∀ d, (ProjectiveNode.conic K).presheaf.map (homOfLE (hI d)).op (aI d) -
        (ProjectiveNode.conic K).presheaf.map (homOfLE (hZ d)).op aZ = c d := by
  let E (d : Bool) := overlapSectionsIso K d (W d) (hr d)
  obtain ⟨r, b, hab⟩ := exists_simultaneous_laurent_difference K (fun d => (E d).hom (c d))
  let aZ := (affineImageSectionsIso (nodeChart K)).inv r
  let aI (d : Bool) := (affineImageSectionsIso (infinityChart K d)).inv (b d)
  refine ⟨aZ, aI, ?_⟩
  intro d
  have hnZ : (ProjectiveNode.conic K).presheaf.map (homOfLE (hZ d)).op ≫ (E d).hom =
      (affineImageSectionsIso (nodeChart K)).hom ≫ CommRingCat.ofHom (nodeLaurent K d) := by
    have hn (U : (ProjectiveNode.conic K).Opens)
        (hU : U = (conicOverlap K d).opensRange) (h : U ≤ (nodeChart K).opensRange) :
        (ProjectiveNode.conic K).presheaf.map (homOfLE h).op ≫
          (overlapSectionsIso K d U hU).hom =
          (affineImageSectionsIso (nodeChart K)).hom ≫ CommRingCat.ofHom (nodeLaurent K d) := by
      subst U
      exact overlap_node_sections K d _
    exact hn (W d) (hr d) (hZ d)
  have hnI : (ProjectiveNode.conic K).presheaf.map (homOfLE (hI d)).op ≫ (E d).hom =
      (affineImageSectionsIso (infinityChart K d)).hom ≫
        CommRingCat.ofHom Polynomial.toLaurent := by
    have hn (U : (ProjectiveNode.conic K).Opens)
        (hU : U = (conicOverlap K d).opensRange) (h : U ≤ (infinityChart K d).opensRange) :
        (ProjectiveNode.conic K).presheaf.map (homOfLE h).op ≫
          (overlapSectionsIso K d U hU).hom =
          (affineImageSectionsIso (infinityChart K d)).hom ≫
            CommRingCat.ofHom Polynomial.toLaurent := by
      subst U
      exact overlap_infinity_sections K d _
    exact hn (W d) (hr d) (hI d)
  have hz := ConcreteCategory.congr_hom hnZ aZ
  have hi := ConcreteCategory.congr_hom hnI (aI d)
  change (E d).hom ((ProjectiveNode.conic K).presheaf.map (homOfLE (hZ d)).op aZ) =
    nodeLaurent K d ((affineImageSectionsIso (nodeChart K)).hom aZ) at hz
  change (E d).hom ((ProjectiveNode.conic K).presheaf.map (homOfLE (hI d)).op (aI d)) =
    Polynomial.toLaurent ((affineImageSectionsIso (infinityChart K d)).hom (aI d)) at hi
  dsimp only [aZ] at hz
  dsimp only [aI] at hi
  rw [Iso.inv_hom_id_apply] at hz hi
  apply (E d).commRingCatIsoToRingEquiv.injective
  change (E d).hom (_ - _) = (E d).hom (c d)
  rw [map_sub, hi, hz]
  exact hab d

end WP.AlgebraicGeometry.NodalH1
