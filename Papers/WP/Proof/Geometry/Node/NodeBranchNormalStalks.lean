import Papers.WP.Proof.Geometry.Node.NodeIntegralClosure
import Papers.WP.Proof.Geometry.Node.NodeBranchFiniteScheme

/-! The actual source spectrum has integrally closed domain stalks. Mathlib
has no general normal-scheme predicate here, so the local-ring content is
proved directly, using the actual two branch open immersions. -/
noncomputable section
namespace WP.Geometry.NodeNormalization
open Polynomial NodeAlgebra NodeBranchFinite AlgebraicGeometry CategoryTheory

section Domain
variable (K : Type*) [CommRing K] [IsDomain K]

omit [IsDomain K] in
theorem leftBranch_openImmersion : IsOpenImmersion (leftBranchMorphism K) := by
  let : Algebra (BranchProduct K) K[X] := (RingHom.fst K[X] K[X]).toAlgebra
  exact IsOpenImmersion.of_isLocalization (R := BranchProduct K) (S := K[X]) (1, 0)

omit [IsDomain K] in
theorem rightBranch_openImmersion : IsOpenImmersion (rightBranchMorphism K) := by
  let : Algebra (BranchProduct K) K[X] := (RingHom.snd K[X] K[X]).toAlgebra
  exact IsOpenImmersion.of_isLocalization (R := BranchProduct K) (S := K[X]) (0, 1)

omit [IsDomain K] in
theorem branch_spectrum_cover (p : Spec (CommRingCat.of (BranchProduct K))) :
    (∃ q : Spec (CommRingCat.of K[X]), leftBranchMorphism K q = p) ∨
      ∃ q : Spec (CommRingCat.of K[X]), rightBranchMorphism K q = p := by
  rcases (Ideal.ideal_prod_prime p.asIdeal).mp p.isPrime with
    ⟨J, hJp, hJ⟩ | ⟨J, hJp, hJ⟩
  · left
    refine ⟨⟨J, hJp⟩, ?_⟩
    apply PrimeSpectrum.ext
    ext a
    change (RingHom.fst K[X] K[X]) a ∈ J ↔ a ∈ p.asIdeal
    simp [hJ]
  · right
    refine ⟨⟨J, hJp⟩, ?_⟩
    apply PrimeSpectrum.ext
    ext a
    change (RingHom.snd K[X] K[X]) a ∈ J ↔ a ∈ p.asIdeal
    simp [hJ]

end Domain
section Field
variable (K : Type*) [Field K]

theorem polynomial_stalk_normal (q : Spec (CommRingCat.of K[X])) :
    IsDomain ((Spec (CommRingCat.of K[X])).presheaf.stalk q) ∧
      IsIntegrallyClosed ((Spec (CommRingCat.of K[X])).presheaf.stalk q) := by
  let : q.asIdeal.IsPrime := q.isPrime
  let : IsIntegrallyClosed K[X] := polynomial_integrallyClosed K
  let : IsIntegrallyClosed (Localization.AtPrime q.asIdeal) :=
    isIntegrallyClosed_of_isLocalization _ q.asIdeal.primeCompl
      q.asIdeal.primeCompl_le_nonZeroDivisors
  let : Algebra K[X] ((structurePresheafInCommRingCat K[X]).stalk q) :=
    (StructureSheaf.toStalk K[X] q).hom.toAlgebra
  let e := (StructureSheaf.stalkIso K[X] q).toRingEquiv
  exact ⟨MulEquiv.isDomain _ e.symm.toMulEquiv, IsIntegrallyClosed.of_equiv e⟩

/-- The standard local-ring normality condition on the actual branch spectrum. -/
theorem branch_stalk_normal (p : Spec (CommRingCat.of (BranchProduct K))) :
    IsDomain ((Spec (CommRingCat.of (BranchProduct K))).presheaf.stalk p) ∧
      IsIntegrallyClosed ((Spec (CommRingCat.of (BranchProduct K))).presheaf.stalk p) := by
  rcases branch_spectrum_cover K p with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · let := leftBranch_openImmersion K
    have hn := polynomial_stalk_normal K q
    let := hn.1
    let := hn.2
    let e := (asIso ((leftBranchMorphism K).stalkMap q)).commRingCatIsoToRingEquiv
    exact ⟨MulEquiv.isDomain _ e.toMulEquiv, IsIntegrallyClosed.of_equiv e.symm⟩
  · let := rightBranch_openImmersion K
    have hn := polynomial_stalk_normal K q
    let := hn.1
    let := hn.2
    let e := (asIso ((rightBranchMorphism K).stalkMap q)).commRingCatIsoToRingEquiv
    exact ⟨MulEquiv.isDomain _ e.toMulEquiv, IsIntegrallyClosed.of_equiv e.symm⟩

theorem complexBranch_stalk_normal (p : Spec (CommRingCat.of (BranchProduct ℂ))) :
    IsDomain ((Spec (CommRingCat.of (BranchProduct ℂ))).presheaf.stalk p) ∧
      IsIntegrallyClosed ((Spec (CommRingCat.of (BranchProduct ℂ))).presheaf.stalk p) :=
  branch_stalk_normal ℂ p

end Field
end WP.Geometry.NodeNormalization
