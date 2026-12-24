import Papers.WP.Proof.AlgebraicGeometry.ActualBranchGenericEtaleTransfer

/-! Away from the generic origin of a line chart the finite algebra is étale. -/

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

theorem affine_etale {M C : Type} [CommRing M] [CommRing C] [Algebra M C]
    (he : Etale (Spec.algebraMap M C)) : Algebra.Etale M C :=
  RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp he)

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]
    {X N T : Scheme.{0}} {p : T ⟶ Spec (CommRingCat.of R)}
    {i : X ⟶ N} {j : N ⟶ T}
    {q : X ⟶ Spec (CommRingCat.of K)} {f : X ⟶ projectiveLine K}
    {u : projectiveLine K ⟶ T}

local notation "η" => Spec.algebraMap R K
local notation "π" => lineStructureMorphism K

variable [IsFractionRing R K]
    {A B L : Type} [CommRing A] [CommRing B] [CommRing L] [Algebra A B] [Algebra A L]
    [Algebra R A]

theorem generic_lift (hL : ∀ r : R⁰, IsUnit (algebraMap A L (algebraMap R A r))) :
    ∃ a : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K),
      Spec.algebraMap A L ≫ Spec.algebraMap R A = a ≫ η := by
  let _ := ((algebraMap A L).comp (algebraMap R A)).toAlgebra
  have h (r : R⁰) : IsUnit (algebraMap R L r) := hL r
  let a : K →+* L := IsLocalization.lift h
  refine ⟨Spec.map (CommRingCat.ofHom a), ?_⟩
  unfold Spec.algebraMap
  rw [← Spec.map_comp, ← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => ?_))
  exact (IsLocalization.lift_eq h x).symm

theorem line_generic_etale (J : Boundary K)
    (hY : IsPullback u (π) p (η)) (hX : IsPullback i q (j ≫ p) (η))
    (he : i ≫ j = f ≫ u) (hf : f ≫ π = q) (het : Etale (f ∣_ J.complement))
    (b : Fin J.size → (Spec (CommRingCat.of R) ⟶ T))
    (hb : ∀ l, J.marks l ≫ u = η ≫ b l)
    (hL : ∀ r : R⁰, IsUnit (algebraMap A L (algebraMap R A r)))
    {v : Spec (CommRingCat.of A) ⟶ T} (hv : v ≫ p = Spec.algebraMap R A)
    {w : Spec (CommRingCat.of B) ⟶ N} (hw : IsPullback w (Spec.algebraMap A B) j v)
    (t : A) (hx : ∀ l z, v z ∈ Set.range (b l) → t ∈ z.asIdeal) :
    Algebra.FormallyUnramified (Localization.Away (algebraMap A L t))
      (Localization.Away (algebraMap A L t) ⊗[L] (L ⊗[A] B)) := by
  let M := Localization.Away (algebraMap A L t)
  let e := Spec.algebraMap L M
  have H := ((tensor_square (A := L) (B := L ⊗[A] B) (L := M)).paste_horiz
    (tensor_square (A := A) (B := B) (L := L))).paste_horiz hw
  obtain ⟨a, ha⟩ := generic_lift (K := K) hL
  have hs : ((e ≫ Spec.algebraMap A L) ≫ v) ≫ p = (e ≫ a) ≫ η := by
    rw [Category.assoc, hv, Category.assoc, ha, Category.assoc]
  have he' : Etale (Spec.algebraMap M (M ⊗[L] (L ⊗[A] B))) := by
    refine generic_etale_transfer J hY hX he hf het b hb H (e ≫ a) hs fun l => ?_
    apply Set.disjoint_left.mpr
    rintro _ ⟨z, rfl⟩ hz
    have hm : algebraMap L M (algebraMap A L t) ∈ z.asIdeal := hx l _ hz
    exact z.asIdeal.notMem_of_isUnit (IsLocalization.Away.algebraMap_isUnit _) hm
  have := affine_etale he'
  exact inferInstanceAs (Algebra.FormallyUnramified M (M ⊗[L] (L ⊗[A] B)))

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
