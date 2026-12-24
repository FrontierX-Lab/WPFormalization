import Papers.WP.Proof.AlgebraicGeometry.ActualScalarGluedAtlas
import Mathlib.AlgebraicGeometry.Noetherian

/-! A finite union of affine opens of a locally Noetherian model contains
the entire compact scalar extension. This gives an actual Noetherian
model with the same original scalar extension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

/-- A literal Noetherian open model of a compact scalar extension, with
the same original structure morphism. -/
theorem exists_actualNoetherianOpenScalarModel {S T Y : Scheme.{0}}
    (s : T ⟶ S) (p : Y ⟶ S) [IsLocallyNoetherian S] [LocallyOfFiniteType p]
    [CompactSpace ↥(pullback s p)] :
    ∃ (U : Y.Opens) (E : pullback s p ≅ pullback s (U.ι ≫ p)),
      IsNoetherian U.toScheme ∧ E.hom ≫ pullback.fst s (U.ι ≫ p) = pullback.fst s p := by
  classical
  let D := Y.affineCover
  let f := pullback.snd s p
  let V (j : D.I₀) := (D.f j).opensRange
  have hU : (Set.univ : Set (pullback (C := Scheme) s p)) ⊆
      ⋃ j, (f ⁻¹ᵁ V j : Set (pullback (C := Scheme) s p)) := by
    intro x _
    obtain ⟨j, z, hz⟩ := D.exists_eq (f x)
    exact Set.mem_iUnion.mpr ⟨j, ⟨z, hz⟩⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun j ↦ (f ⁻¹ᵁ V j : Set (pullback (C := Scheme) s p))) (fun j ↦ (f ⁻¹ᵁ V j).isOpen) hU
  let U : Y.Opens := ⟨⋃ j ∈ F, (V j : Set Y), isOpen_biUnion fun j _ ↦ (V j).isOpen⟩
  have hU_compact : IsCompact (U : Set Y) := by
    apply F.isCompact_biUnion
    intro j _
    exact isCompact_range (D.f j).continuous
  have _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  have _ : CompactSpace ↥U.toScheme := isCompact_iff_compactSpace.mp hU_compact
  have hNoeth : IsNoetherian U.toScheme := {}
  have hPre : f ⁻¹ᵁ U = ⊤ := by
    apply Opens.ext
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨j, hj, hx⟩ := Set.mem_iUnion₂.mp (hF (show x ∈ Set.univ from trivial))
    exact Set.mem_iUnion₂.mpr ⟨j, hj, hx⟩
  let L := actualScalarChartMap_isPullback s p (U.ι ≫ p) U.ι rfl
  let m := actualScalarChartMap s p (U.ι ≫ p) U.ι rfl
  have _ : IsOpenImmersion m := MorphismProperty.of_isPullback L.flip inferInstance
  have hRange : m.opensRange = ⊤ := by
    apply Opens.ext
    change Set.range m = Set.univ
    have hI := congrArg SetLike.coe (Scheme.Hom.opensRange_comp_of_isIso
      L.isoPullback.hom (pullback.fst f U.ι))
    change Set.range (L.isoPullback.hom ≫ pullback.fst f U.ι) =
      Set.range (pullback.fst f U.ι) at hI
    rw [← show L.isoPullback.hom ≫ pullback.fst f U.ι = m from L.isoPullback_hom_fst,
      hI, IsOpenImmersion.range_pullbackFst,
      Scheme.Opens.opensRange_ι, hPre]
    rfl
  have _ : IsIso m := isIso_of_isOpenImmersion_of_opensRange_eq_top m hRange
  refine ⟨U, (asIso m).symm, hNoeth, ?_⟩
  have hM : m ≫ pullback.fst s p = pullback.fst s (U.ι ≫ p) :=
    actualScalarChartMap_fst s p _ _ _
  change inv m ≫ pullback.fst s (U.ι ≫ p) = pullback.fst s p
  rw [← hM, IsIso.inv_hom_id_assoc]

end WP.AlgebraicGeometry.MarkedCurves
