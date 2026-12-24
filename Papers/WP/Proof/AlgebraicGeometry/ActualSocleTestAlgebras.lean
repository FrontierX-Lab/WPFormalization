import Papers.WP.Proof.AlgebraicGeometry.ActualSocleConicCoordinates

/-! Affine chart coordinates and equations of the original closed conic. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

open SocleCover
open WP.Geometry WP.Geometry.NodeAlgebra WP.Geometry.ProjectiveZeroFiber
open WP.Geometry.ProjectiveSmoothing WP.Geometry.ProjectiveSmoothingSections
open WP.Geometry.ProjectiveMarkedSmoothing
open scoped WP.Geometry.ProjectiveZeroFiber WP.Geometry.ProjectiveSmoothing

variable {X X₀ T S : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]
local notation "SB" => Spec (CommRingCat.of B)
local notation "SA" => Spec (CommRingCat.of A)

variable [Algebra A B]

local notation "ι" => algebraMap A B
variable {e : A} {x y : B}
local notation "δ" => ι e
local notation "P" => Polynomial (Polynomial ℂ)
local notation "L" => Spec (CommRingCat.of P)

variable {H D : Type} [CommRing H] [CommRing D] [Algebra A H] [Algebra A D]
local notation "κ" => algebraMap A D
local notation "η" => algebraMap A H

local notation "Q" => ProjectiveSmoothing.structureMorphism ℂ
local notation "Z" => familyZEmbedding ℂ
local notation "W" => familyInfinityEmbedding ℂ
local notation "SC" => Spec (CommRingCat.of (closed e))
local notation "SCB" => Spec (CommRingCat.of (closed δ))
local notation "SD" => Spec (CommRingCat.of D)

variable (σ : ℂ →+* A) {t : A}

theorem algebra_test (u : SD ⟶ SB) (h : u ≫ Spec.algebraMap A B = Spec.algebraMap A D) :
    ∃ i : B →ₐ[A] D, test i = u := by
  rw [← Spec.map_preimage u, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp] at h
  let i : B →ₐ[A] D := ⟨(Spec.preimage u).hom,
    fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) x⟩
  exact ⟨i, Spec.map_preimage u⟩

theorem overlap_algebra {g : X ⟶ SA} [IsSeparated g] (a : SB ⟶ X) (d : SD ⟶ X)
    (ha : a ≫ g = Spec.algebraMap A B) (hd : d ≫ g = Spec.algebraMap A D) :
    ∃ (H : Type) (_ : CommRing H) (_ : Algebra A H) (i : B →ₐ[A] H) (j : D →ₐ[A] H),
      IsPullback (test i) (test j) a d := by
  let : IsAffineHom a := IsAffineHom.of_comp a g
  let Y := pullback a d
  let : IsAffine Y := isAffine_of_isAffineHom (pullback.snd a d)
  let u := Y.isoSpec.inv ≫ pullback.fst a d
  let v := Y.isoSpec.inv ≫ pullback.snd a d
  let : Algebra A Γ(Y, ⊤) := (Spec.preimage (u ≫ Spec.algebraMap A B)).hom.toAlgebra
  have hu : u ≫ Spec.algebraMap A B = Spec.algebraMap A Γ(Y, ⊤) :=
    (Spec.map_preimage _).symm
  have hv : v ≫ Spec.algebraMap A D = Spec.algebraMap A Γ(Y, ⊤) := by
    rw [← hu, ← ha, ← hd, ← Category.assoc, ← Category.assoc]
    simp only [u, v, Category.assoc, pullback.condition]
  obtain ⟨i, hi⟩ := algebra_test u hu
  obtain ⟨j, hj⟩ := algebra_test v hv
  refine ⟨Γ(Y, ⊤), inferInstance, inferInstance, i, j, ?_⟩
  rw [hi, hj]
  apply (IsPullback.of_hasPullback a d).of_iso Y.isoSpec
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
  all_goals simp only [u, v, Iso.refl_hom, Category.comp_id, Category.id_comp, Iso.hom_inv_id_assoc]

theorem section_algebra {g : X ⟶ SA} (a : SB ⟶ X) [IsOpenImmersion a]
    (ha : a ≫ g = Spec.algebraMap A B) (s : SA ⟶ X) (hs : s ≫ g = 𝟙 _)
    (hc : Set.range s ⊆ Set.range a) : ∃ i : B →ₐ[A] A, test i ≫ a = s := by
  let u := IsOpenImmersion.lift a s hc
  have hu : u ≫ a = s := IsOpenImmersion.lift_fac _ _ _
  have hv : u ≫ Spec.algebraMap A B = Spec.algebraMap A A := by
    rw [← ha, ← Category.assoc, hu, hs]
    exact (Spec.map_id _).symm
  obtain ⟨i, hi⟩ := algebra_test u hv
  exact ⟨i, by rw [hi, hu]⟩

end WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode
