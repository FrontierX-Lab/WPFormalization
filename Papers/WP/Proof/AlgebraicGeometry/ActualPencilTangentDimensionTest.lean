import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSmoothTangent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableAtlasDimensionComparison

/-! Detection of relative dimension by the tangent spaces on affine opens. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice

local notation "K" => Spec (CommRingCat.of ℂ)

variable {T S R V W U A : Scheme.{0}} {g n : ℕ} {q : T ⟶ K} {p : S ⟶ K} {r : R ⟶ K}
    {G : StableMarkedCurveFamily T g n} {F : StableMarkedCurveFamily S g n}
    {H : StableMarkedCurveFamily R g n}

open StableMarkedFamilyOver TopologicalSpace Module


theorem tangent_dimension_of_smooth {B : Type} [CommRing B]
    (f : ℂ →+* B) (w : B →+* ℂ) {n : ℕ} [h : SmoothOfRelativeDimension n (sp f)] :
    finrank ℂ (tangent f w) = n :=
  Tangent.absolute f w ((HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)).mp h)

theorem exists_algebra_point (B : Type) [CommRing B] [Algebra ℂ B]
    [LocallyOfFiniteType (Spec.algebraMap ℂ B)] (y : Spec (CommRingCat.of B)) :
    Nonempty (B →ₐ[ℂ] ℂ) := by
  let b := Spec.algebraMap ℂ B
  let : JacobsonSpace ↥(Spec (CommRingCat.of B)) := LocallyOfFiniteType.jacobsonSpace b
  obtain ⟨x, _, hxc⟩ := nonempty_inter_closedPoints
    (show (Set.univ : Set (Spec (CommRingCat.of B))).Nonempty from ⟨y, trivial⟩)
    isClosed_univ.isLocallyClosed
  let u := pointOfClosedPoint b x hxc
  have hu : u ≫ b = 𝟙 _ := pointOfClosedPoint_comp b x hxc
  let f := (Spec.preimage u).hom
  have hf : sp f = u := Spec.map_preimage _
  have he : f.comp (algebraMap ℂ B) = RingHom.id ℂ := by
    apply sp_inj
    rw [sp_comp, hf]
    exact hu.trans (Spec.map_id _).symm
  exact ⟨⟨f, fun z => DFunLike.congr_fun he z⟩⟩

theorem tangent_iff_dimension (p : S ⟶ K) [Smooth p] (d : ℕ) :
    SmoothOfRelativeDimension d p ↔
      ∀ {A : Type} [CommRing A] [Algebra ℂ A] (j : Spec (CommRingCat.of A) ⟶ S),
        IsOpenImmersion j → j ≫ p = Spec.algebraMap ℂ A →
        ∀ a : A →ₐ[ℂ] ℂ, finrank ℂ (tangent (algebraMap ℂ A) a.toRingHom) = d := by
  constructor
  · intro hd A _ _ j hj hjp a
    have : SmoothOfRelativeDimension d (sp (algebraMap ℂ A)) := by
      change SmoothOfRelativeDimension d (Spec.algebraMap ℂ A)
      rw [← hjp, ← zero_add d]
      infer_instance
    exact tangent_dimension_of_smooth _ _
  intro h
  classical
  choose U m hx hU using actualSmooth_exists_fixedRelativeDimensionNeighbourhood p
  have hc : ⨆ x, U x = ⊤ := by
    rw [eq_top_iff]
    exact fun x _ => Opens.mem_iSup.mpr ⟨x, hx x⟩
  apply (IsZariskiLocalAtSource.iff_of_iSup_eq_top U (P := @SmoothOfRelativeDimension d) hc).mpr
  intro x
  have := hU x
  obtain ⟨B, j, hj, z, _⟩ := Scheme.exists_Spec_apply_eq (X := (U x).toScheme)
    ⟨x, hx x⟩
  let f := (Spec.preimage (j ≫ (U x).ι ≫ p)).hom
  let : Algebra ℂ B := f.toAlgebra
  have hf : sp f = j ≫ (U x).ι ≫ p := Spec.map_preimage _
  have : SmoothOfRelativeDimension (m x) (sp f) := by rw [hf, ← zero_add (m x)]; infer_instance
  have : LocallyOfFiniteType (Spec.algebraMap ℂ B) := by
    change LocallyOfFiniteType (sp f)
    rw [hf]
    infer_instance
  obtain ⟨a⟩ := exists_algebra_point B z
  have h₁ := h (j ≫ (U x).ι) inferInstance (by rw [Category.assoc]; exact hf.symm) a
  have he : m x = d := (tangent_dimension_of_smooth (n := m x) f a.toRingHom).symm.trans h₁
  exact he ▸ hU x


end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
