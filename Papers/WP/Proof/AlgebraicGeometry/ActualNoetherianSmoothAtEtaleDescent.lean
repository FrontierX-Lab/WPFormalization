import Papers.WP.Proof.AlgebraicGeometry.ActualNoetherianAffineSmoothAtEtaleDescent

/-! A smooth étale lift reaches the original relative smooth locus over any noetherian base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry

/-- A true étale chart smooth of relative dimension one detects smoothness
of the original morphism at the original point, on a noetherian base. -/
theorem actual_mem_smoothLocus_of_etale_relativeOne {X Y Z : Scheme.{0}} [IsLocallyNoetherian Y]
    (q : X ⟶ Y) [LocallyOfFinitePresentation q] (e : Z ⟶ X)
    [Etale e] [SmoothOfRelativeDimension 1 (e ≫ q)] (z : Z) : e z ∈ q.smoothLocus := by
  obtain ⟨V, hV, hz, _⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : Y.Opens))
    (show q (e z) ∈ (⊤ : Y.Opens) from trivial)
  let U := q ⁻¹ᵁ V
  let q' := q ∣_ V
  let e' := e ∣_ U
  let z' : ↥(e ⁻¹ᵁ U).toScheme := ⟨z, hz⟩
  let : Etale e' := MorphismProperty.of_isPullback (P := @Etale) (isPullback_morphismRestrict e U).flip inferInstance
  let : LocallyOfFinitePresentation q' := MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
    (isPullback_morphismRestrict q V).flip inferInstance
  have h₀ : SmoothOfRelativeDimension 1 ((e ≫ q) ∣_ V) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
      (isPullback_morphismRestrict (e ≫ q) V).flip inferInstance
  let : SmoothOfRelativeDimension 1 (e' ≫ q') := (morphismRestrict_comp e q V) ▸ h₀
  let R := Γ(Y, V)
  let r := hV.isoSpec.hom
  let q₀ := q' ≫ r
  let : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  let : SmoothOfRelativeDimension 1 (e' ≫ q₀) := by
    rw [← Category.assoc]
    exact inferInstanceAs (SmoothOfRelativeDimension (1 + 0) ((e' ≫ q') ≫ r))
  obtain ⟨T, j, hj, ⟨t, hT⟩, hS⟩ := actualAffineGroundSmoothOpen_of_etaleLift q₀ e' z'
  let : IsOpenImmersion j := hj
  let : SmoothOfRelativeDimension 1 (j ≫ q₀) := hS
  let a := j ≫ U.ι
  have ha : a t = e z := by
    change U.ι (j t) = _
    rw [hT]
    change (e' ≫ U.ι) z' = _
    rw [morphismRestrict_ι]
    rfl
  let : IsOpenImmersion a := inferInstance
  let : Smooth (a ≫ q) := by
    have h : a ≫ q = (j ≫ q₀) ≫ hV.isoSpec.inv ≫ V.ι := by
      change (j ≫ U.ι) ≫ q = (j ≫ q' ≫ hV.isoSpec.hom) ≫ hV.isoSpec.inv ≫ V.ι
      rw [Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, morphismRestrict_ι]
    rw [h]
    let : Smooth (j ≫ q₀) := SmoothOfRelativeDimension.smooth 1 (j ≫ q₀)
    let : Smooth hV.isoSpec.inv := inferInstance
    let : Smooth V.ι := inferInstance
    exact inferInstanceAs (Smooth ((j ≫ q₀) ≫ (hV.isoSpec.inv ≫ V.ι)))
  have hmem : t ∈ a ⁻¹ᵁ q.smoothLocus := by
    rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
    trivial
  exact ha ▸ hmem

end WP.AlgebraicGeometry
