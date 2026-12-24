import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalExpansionLineDisplacement
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveLineDisplacementRigidity

/-! Triviality of the kernel of the actual universal expansion contraction,
including over nonreduced locally Noetherian bases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated] {g : ℕ}
    (F : StableMarkedCurveFamily S g 0) (s : S ⟶ F.prestable.curve)
    (hs : s ≫ F.prestable.projection = 𝟙 S)

private abbrev E := actualMarkedFamilyOfUniversalSection F s
private abbrev c := actualUniversalExpansionToOriginal F s

include hs in
/-- An automorphism of the expanded marked family commuting with contraction
is the identity on the original base, including its nilpotent directions. -/
theorem actualUniversalExpansion_kernel_rigid (a : E F s ⟶ E F s)
    (ha : a.iso.hom ≫ c F s = c F s) : a = 𝟙 _ := by
  by_contra hne
  obtain ⟨B, _, _, _, y, x, hx, hm, hk, A, _, _, _, j, _, H, hj, hc, hr, hn, _⟩ :=
    actualUniversalExpansion_kernel_nonzero_socleDisplacement F s hs a ha hne
  let T := Spec (CommRingCat.of B)
  let z := IsLocalRing.closedPoint B
  let k := T.residueField z
  let K := AlgebraicClosure k
  let v : Spec (CommRingCat.of K) ⟶ T := Spec.algebraMap k K ≫ T.fromSpecResidueField z
  obtain ⟨d, t, V, ht, hV, ho, h₀, h₁, h₂, hmoves⟩ :=
    actualUniversalExpansion_nonzero_lineDisplacement F s hs x hx hm hk a ha y v hc hr hj H hn
  obtain ⟨R, _, _, _, w, hw, he⟩ := d.exists_fixed_in_open t ht h₀ h₁ h₂ V ho hV
  exact hmoves w hw he

include hs in
/-- Two arrows to the expanded family from any marked stable family with
the same contraction are equal, over the entire base. -/
theorem actualUniversalExpansion_eq_of_contraction {G : StableMarkedCurveFamily S g 1}
    (a b : G ⟶ E F s) (h : a.iso.hom ≫ c F s = b.iso.hom ≫ c F s) : a = b := by
  have he : a.symm.trans b = (𝟙 (E F s) : E F s ⟶ E F s) := by
    apply actualUniversalExpansion_kernel_rigid F s hs
    change (a.iso.inv ≫ b.iso.hom) ≫ c F s = _
    rw [Category.assoc, ← h, Iso.inv_hom_id_assoc]
  have ee : a.iso.inv ≫ b.iso.hom = 𝟙 _ :=
    congrArg (fun f : E F s ⟶ E F s => f.iso.hom) he
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  rw [← Iso.hom_inv_id_assoc a.iso b.iso.hom, ee, Category.comp_id]

end WP.AlgebraicGeometry.MarkedCurves
