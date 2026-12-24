import Papers.WP.Proof.AlgebraicGeometry.ActualBranchGenericLineEtale
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceLineGeneric

/-! Geometric line windows satisfy the generic local trace hypothesis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open scoped TensorProduct nonZeroDivisors
open IsLocalRing StableBranchCover WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents
open Polynomial WP.Geometry.NodeAlgebra

theorem affine_surjection_injective {A B : Type} [CommRing A] [CommRing B] [IsDomain A]
    [Algebra A B] [Surjective (Spec.algebraMap A B)] :
    Function.Injective (algebraMap A B) := by
  let x : PrimeSpectrum A := ⟨⊥, inferInstance⟩
  obtain ⟨y, hy⟩ := (Spec.algebraMap A B).surjective x
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  have hm : a ∈ (Spec.algebraMap A B y).asIdeal :=
    show algebraMap A B a ∈ y.asIdeal from ha.symm ▸ y.asIdeal.zero_mem
  rw [hy] at hm
  exact Ideal.mem_bot.mp hm

theorem line_local_domain {R : Type} [CommRing R] [IsDomain R] (s : R[X]) (hs : s ≠ 0) :
    IsDomain (Localization (Algebra.algebraMapSubmonoid (Localization.Away s) R⁰)) := by
  let A := Localization.Away s
  have : IsDomain A := IsLocalization.Away.isDomain A hs
  have hi : Function.Injective (algebraMap R A) := by
    rw [IsScalarTower.algebraMap_eq R R[X] A]
    exact (IsLocalization.injective A
      (powers_le_nonZeroDivisors_of_noZeroDivisors hs)).comp C_injective
  refine IsLocalization.isDomain_of_le_nonZeroDivisors (M := Algebra.algebraMapSubmonoid A R⁰)
    (Localization (Algebra.algebraMapSubmonoid A R⁰)) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hi hx

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]
    {C N T : Scheme.{0}} {p : T ⟶ Spec (CommRingCat.of R)}
    {i : C ⟶ N} {j : N ⟶ T}
    {q : C ⟶ Spec (CommRingCat.of K)} {f : C ⟶ projectiveLine K}
    {u : projectiveLine K ⟶ T}

local notation "η" => Spec.algebraMap R K
local notation "π" => lineStructureMorphism K

variable [IsFractionRing R K] [IsDomain R] [ValuationRing R] [Algebra ℂ R]
    [IsAlgClosed K] [IsIntegral C] [LocallyOfFiniteType q] [Surjective j] {x : T}

set_option maxHeartbeats 1600000 in
-- Compare the generic schemes before and after the restriction to the local trace algebra.
theorem Disc.line_generic (D : Disc p x (lineCoordinate R)) (J : Boundary K)
    (hY : IsPullback u (π) p (η)) (hX : IsPullback i q (j ≫ p) (η))
    (he : i ≫ j = f ≫ u) (hf : f ≫ π = q) (het : Etale (f ∣_ J.complement))
    (b : Fin J.size → (Spec (CommRingCat.of R) ⟶ T))
    (hb : ∀ l, J.marks l ≫ u = η ≫ b l)
    {B : Type} [CommRing B] [Algebra (Localization.Away D.s) B] [Algebra R B]
    [IsScalarTower R (Localization.Away D.s) B]
    {w : Spec (CommRingCat.of B) ⟶ N} [IsOpenImmersion w]
    (hw : IsPullback w (Spec.algebraMap (Localization.Away D.s) B) j D.inc)
    (hwbase : w ≫ j ≫ p = Spec.algebraMap R B)
    (hs : ∀ z, SmoothAt q z) (hd : topologicalKrullDim C ≤ 1)
    (hx : ∀ l z, D.inc z ∈ Set.range (b l) →
      algebraMap R[X] (Localization.Away D.s) X ∈ z.asIdeal) :
    LineGeneric R (Localization.Away D.s) B := by
  let A := Localization.Away D.s
  let L := Localization (Algebra.algebraMapSubmonoid A R⁰)
  have hs' : D.s ≠ 0 := fun e => D.unit.ne_zero (by rw [e, eval_zero])
  have : IsDomain A := IsLocalization.Away.isDomain A hs'
  have : IsDomain L := line_local_domain D.s hs'
  have : Surjective (Spec.algebraMap A B) :=
    MorphismProperty.of_isPullback hw inferInstance
  have hi := affine_surjection_injective (A := A) (B := B)
  have : IsDedekindDomain (L ⊗[A] B) :=
    generic_dedekind (L := L) (A := A) hX hs hd w hwbase
  have hL (r : R⁰) : IsUnit (algebraMap A L (algebraMap R A r)) :=
    IsLocalization.map_units L (⟨algebraMap R A r, r, r.property, rfl⟩ :
      Algebra.algebraMapSubmonoid A R⁰)
  have := line_generic_etale J hY hX he hf het b hb hL D.base hw (algebraMap R[X] A X) hx
  exact BranchTrace.line_generic (U := L) D.s D.unit hi

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
