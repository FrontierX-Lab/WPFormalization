import Papers.WP.Proof.AlgebraicGeometry.ActualBranchGenericNodeWindow
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchGenericNodeAlgebra

/-! Over a node window the generic algebra is unramified over the quadratic model. -/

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

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]
    {X N T : Scheme.{0}} {p : T ⟶ Spec (CommRingCat.of R)}
    {i : X ⟶ N} {j : N ⟶ T}
    {q : X ⟶ Spec (CommRingCat.of K)} {f : X ⟶ projectiveLine K}
    {u : projectiveLine K ⟶ T}

local notation "η" => Spec.algebraMap R K
local notation "π" => lineStructureMorphism K

variable {G P A H L : Type} [CommRing G] [CommRing P] [CommRing A] [CommRing H]
    [CommRing L] [Algebra G P] [Algebra G A] [Algebra G H] [Algebra P H] [Algebra A H]
    [IsScalarTower G P H] [IsScalarTower G A H] [Algebra G L] [Algebra A L]
    [IsScalarTower G A L]
variable {B : Type} [CommRing B] [Algebra A B] [Algebra H B] [Algebra P B]
    [IsScalarTower A H B] [IsScalarTower P H B]
variable [IsFractionRing R K] [Algebra R A] [Algebra R H] [IsScalarTower R A H]

theorem node_generic_etale (J : Boundary K)
    (hY : IsPullback u (π) p (η)) (hX : IsPullback i q (j ≫ p) (η))
    (he : i ≫ j = f ≫ u) (hf : f ≫ π = q) (het : Etale (f ∣_ J.complement))
    (b : Fin J.size → (Spec (CommRingCat.of R) ⟶ T))
    (hb : ∀ l, J.marks l ≫ u = η ≫ b l)
    (hL : ∀ r : R⁰, IsUnit (algebraMap A L (algebraMap R A r)))
    {v : Spec (CommRingCat.of H) ⟶ T} (hv : v ≫ p = Spec.algebraMap R H)
    {w : Spec (CommRingCat.of B) ⟶ N} (hw : IsPullback w (Spec.algebraMap H B) j v)
    (s : G) [IsLocalization.Away s A] [IsLocalization.Away (algebraMap G P s) H]
    (hc : ∀ l, Disjoint (Set.range v) (Set.range (b l))) :
    ∃ _ : Algebra (L ⊗[G] P) (L ⊗[A] B),
      IsScalarTower L (L ⊗[G] P) (L ⊗[A] B) ∧
      Algebra.FormallyUnramified (L ⊗[G] P) (L ⊗[A] B) ∧
      ∀ z : P, (1 : L) ⊗ₜ[A] algebraMap P B z =
        algebraMap (L ⊗[G] P) (L ⊗[A] B) (1 ⊗ₜ[G] z) := by
  obtain ⟨t, ht, ht'⟩ := node_tensor_window (P := P) (A := A) (H := H) (L := L) s
  obtain ⟨z, hz, hz', hp⟩ := node_tensor_source (B := B) ht ht'
  obtain ⟨a, ha⟩ := generic_lift (K := K) hL
  have hs : (t ≫ v) ≫ p = (Spec.algebraMap L (L ⊗[G] P) ≫ a) ≫ η := by
    rw [Category.assoc, hv, ← affine_tower R A H, ← Category.assoc, ht.w,
      Category.assoc, ha, Category.assoc]
  refine node_tensor_algebra z ?_ hz' hp
  refine generic_etale_transfer J hY hX he hf het b hb (hz.paste_horiz hw)
    (Spec.algebraMap L (L ⊗[G] P) ≫ a) hs fun l => (hc l).mono_left ?_
  rintro _ ⟨q, rfl⟩
  exact ⟨t q, rfl⟩

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
