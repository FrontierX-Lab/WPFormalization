import Papers.WP.Proof.AlgebraicGeometry.ActualClosedUnionNativeCohomology
import Papers.WP.Proof.AlgebraicGeometry.ActualClosedUnionGlobalDifferenceRank
import Papers.WP.Proof.AlgebraicGeometry.ActualRationalCoproductGlobalSections
import Papers.WP.Proof.AlgebraicGeometry.ActualProperCurveConstants
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Arithmetic genus of a genuine proper reduced closed union meeting
along its original finite coproduct of rational points. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus WP.Geometry
open Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} [X.IsSeparated] {m : ℕ} {ι : Type}
  [Fintype ι] [Nonempty ι] (U : Fin m → X.Opens) (q : X ⟶ Spec (CommRingCat.of K))
  (I J : X.IdealSheafData)

private abbrev Q (L : X.IdealSheafData) := L.subschemeι ≫ q
private abbrev W := (I ⊔ J).subscheme
private abbrev S := actualClosedUnionOrderedCechShortComplex U q I J
private abbrev Points (_ : ι) := Spec (CommRingCat.of K)
private abbrev P (e : (∐ Points (K := K) (ι := ι)) ≅ W I J) (i : ι) :=
  Sigma.ι (Points (K := K)) i ≫ e.hom

omit [X.IsSeparated] in
private theorem finrank_top_of_constants (L : X.IdealSheafData)
    (h : Function.Bijective (GroundSections.constants (Q q L))) :
    Module.finrank K ((actualClosedPartGroundStructureSheaf q L).obj.obj (op ⊤)) = 1 := by
  let c := GroundSections.constants (Q q L)
  let f := (initialOpOfTerminal isTerminalTop).to (op (⊤ : L.subscheme.Opens))
  let u : K →ₗ[K] (actualClosedPartGroundStructureSheaf q L).obj.obj (op ⊤) :=
    { __ := c.hom.toAddMonoidHom
      map_smul' := by
        intro a b
        change c (a * b) = L.subscheme.presheaf.map f (c a) * c b
        have hf : f = 𝟙 (op (⊤ : L.subscheme.Opens)) := Subsingleton.elim _ _
        rw [hf, L.subscheme.presheaf.map_id]
        exact map_mul c.hom a b }
  let e := LinearEquiv.ofBijective u h
  exact e.finrank_eq.symm.trans (Module.finrank_self K)

set_option maxHeartbeats 1500000 in
-- Finite dimensionality of the union follows from the actual long exact sequence.
/-- The native arithmetic-genus formula for a schematic closed union
whose two closed parts have only scalar global functions and meet in a
nonempty finite coproduct of original rational points. -/
theorem actualClosedUnion_genus_of_rationalIntersection
    (hIJ : I ⊓ J = ⊥) (hCover : iSup U = ⊤) (hAffine : ∀ i, IsAffineOpen (U i))
    (e : (∐ Points (K := K) (ι := ι)) ≅ W I J)
    (hGround : ∀ i, P I J e i ≫ Q q (I ⊔ J) = 𝟙 _)
    (hI : Function.Bijective (GroundSections.constants (Q q I)))
    (hJ : Function.Bijective (GroundSections.constants (Q q J)))
    [FiniteDimensional K (nativeStructureCohomology (Q q I) 1)]
    [FiniteDimensional K (nativeStructureCohomology (Q q J) 1)] :
    Module.finrank K (nativeStructureCohomology q 1) + 1 =
      Module.finrank K (nativeStructureCohomology (Q q I) 1) +
        Module.finrank K (nativeStructureCohomology (Q q J) 1) + Fintype.card ι := by
  let : IsAffine (W I J) := IsAffine.of_isIso e.inv
  let a : (S U q I J).X₁.homology 1 ≃ₗ[K] nativeStructureCohomology q 1 :=
    actualFiniteOrderedCechHomologyOneEquivNativeStructure q U hCover hAffine
  let b := actualClosedUnion_middleHomologyOneEquiv U q I J hCover hAffine
  let w : (actualClosedPartGroundStructureSheaf q (I ⊔ J)).obj.obj (op ⊤) ≃ₗ[K] (ι → K) :=
    actualRationalCoproductGlobalSectionsEquiv (Q q (I ⊔ J)) e hGround
  let c := actualFiniteOrderedCechTopEquivHomologyZero
    (actualClosedPartGroundStructureSheaf q (I ⊔ J)) U hCover
  let : FiniteDimensional K ((actualClosedPartGroundStructureSheaf q (I ⊔ J)).obj.obj (op ⊤)) :=
    Module.Finite.of_surjective w.symm.toLinearMap w.symm.surjective
  let : FiniteDimensional K ((S U q I J).X₃.homology 0) :=
    Module.Finite.of_surjective c.toLinearMap c.surjective
  let : FiniteDimensional K ((S U q I J).X₂.homology 1) :=
    Module.Finite.of_surjective b.symm.toLinearMap b.symm.surjective
  let h := actualClosedUnionOrderedCech_shortExact U q I J hIJ hAffine
  let h01 : (ComplexShape.up ℕ).Rel 0 1 := rfl
  let δ := (h.δ 0 1 h01).hom
  let r := (HomologicalComplex.homologyMap (S U q I J).f 1).hom
  have hExact : Function.Exact δ r :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (h.homology_exact₁ 0 1 h01)
  let : IsNoetherian K ((S U q I J).X₁.homology 1) :=
    isNoetherian_of_range_eq_ker δ r (LinearMap.exact_iff.mp hExact).symm
  let : FiniteDimensional K (nativeStructureCohomology q 1) :=
    Module.Finite.of_surjective a.toLinearMap a.surjective
  have hI' := finrank_top_of_constants q I hI
  have hJ' := finrank_top_of_constants q J hJ
  let i : ι := Classical.choice inferInstance
  have hW' : (1 : Γ(W I J, ⊤)) ≠ 0 := by
    intro h₀
    have h₁ := congrArg (GroundSections.evaluation (P I J e i)) h₀
    exact one_ne_zero ((map_one (GroundSections.evaluation (P I J e i)).hom).symm.trans
      (h₁.trans (map_zero (GroundSections.evaluation (P I J e i)).hom)))
  have hRange := actualClosedUnionSectionDifference_finrank_range_one q I J hI' hJ' hW'
  have hGenus := actualClosedUnion_finrank_nativeH1 U q I J hIJ hCover hAffine
  rw [actualClosedUnionOrderedCech_finrank_range_homologyZero U q I J hCover, hRange,
    w.finrank_eq, Module.finrank_pi] at hGenus
  exact hGenus

/-- For a genuine proper reduced union with connected closed parts, the
same rational attaching points prove the constant-section hypotheses. -/
theorem actualProperReducedClosedUnion_genus_of_rationalIntersection [IsProper q]
    [IsReduced I.subscheme] [IsReduced J.subscheme]
    [ConnectedSpace I.subscheme] [ConnectedSpace J.subscheme]
    (hIJ : I ⊓ J = ⊥) (hCover : iSup U = ⊤) (hAffine : ∀ i, IsAffineOpen (U i))
    (e : (∐ Points (K := K) (ι := ι)) ≅ W I J)
    (hGround : ∀ i, P I J e i ≫ Q q (I ⊔ J) = 𝟙 _)
    [FiniteDimensional K (nativeStructureCohomology (Q q I) 1)]
    [FiniteDimensional K (nativeStructureCohomology (Q q J) 1)] :
    Module.finrank K (nativeStructureCohomology q 1) + 1 =
      Module.finrank K (nativeStructureCohomology (Q q I) 1) +
        Module.finrank K (nativeStructureCohomology (Q q J) 1) + Fintype.card ι := by
  let i : ι := Classical.choice inferInstance
  have hConstants (L : X.IdealSheafData) [ConnectedSpace L.subscheme] [IsReduced L.subscheme]
      (hL : L ≤ I ⊔ J) : Function.Bijective (GroundSections.constants (Q q L)) := by
    let p := P I J e i ≫ inclusion hL
    refine actualProperReducedConnected_constants (Q q L) p ?_
    change (P I J e i ≫ inclusion hL) ≫ L.subschemeι ≫ q = 𝟙 _
    rw [Category.assoc, ← Category.assoc (inclusion hL), inclusion_subschemeι]
    exact hGround i
  exact actualClosedUnion_genus_of_rationalIntersection U q I J hIJ hCover hAffine e hGround
    (hConstants I le_sup_left) (hConstants J le_sup_right)

end WP.AlgebraicGeometry.MarkedCurves
