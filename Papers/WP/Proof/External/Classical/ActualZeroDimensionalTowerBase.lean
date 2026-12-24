import Papers.WP.Proof.External.Classical.ActualPulledSectionPointTests

/-! Finite support needs one section avoiding the finitely many support points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


namespace GradedSections

variable {K ι : Type} [Field K]

open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback
open Bivariate
variable {W T : Scheme.{0}} {P F G H : W.Modules} {U : W.Opens}
  {q : W ⟶ Spec (CommRingCat.of K)}


theorem section_frame_off_range [IsIntegral W] [IsNoetherian W]
    (s : F ⟶ unit W) (hf : HasUnitFrames F) (hs : s ≠ 0)
    (U : W.Opens) (hu : Disjoint (U : Set W)
      (Set.range (inverseSectionIdeal s hf).subschemeι)) :
    IsIso (s.over U) := by
  let a := (inverseSectionIdeal s hf).subschemeι
  have hd : Disjoint (Set.range U.ι) (Set.range a) := by
    rw [Scheme.Opens.range_ι]
    exact hu
  have hc := actualSectionIdeal_pullbackInclusion_off_range_isIso a U.ι hd
  let R := Scheme.Modules.pullback U.ι
  have h : IsIso (R.map s) := by
    rw [← ideal_inclusion_eq s hf hs, R.map_comp]
    infer_instance
  let G := (Scheme.Modules.overEquiv U).functor
  have hr := (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback U.ι) s).mpr h
  let _ : IsIso (G.map (s.over U)) :=
    (NatIso.isIso_map_iff (Scheme.Modules.overFunctorEquiv U) s).mpr hr
  exact isIso_of_reflects_iso _ G

theorem finite_coordinates_zero [IsProper q] [IsIntegral W] [Infinite K]
    (hp : HasUnitFrames P) (hg : DualGenerated (lineDual P))
    (t : T ⟶ W) [IsClosedImmersion t] (ht : topologicalKrullDim T ≤ 0) :
    FiniteCoordinates q hp (directUnit t) := by
  let _ : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian q
  let _ : CompactSpace ↥W := QuasiCompact.compactSpace_of_compactSpace q
  let _ : AlgebraicGeometry.IsNoetherian W := ⟨⟩
  let _ := actualProperZeroDimensional_isFinite (t ≫ q) ht
  let C : SurfacePointCut q := ⟨T, t, inferInstance, inferInstance⟩
  have hf : (Set.univ : Set T).Finite := (t ≫ q).finite_preimage Set.finite_univ
  have hrs : (Set.range t).Finite := by simpa using hf.image t
  obtain ⟨s, hs⟩ := hg.avoid (q := q) (hrs.insert (genericPoint W))
  have hn := (hs _ (Set.mem_insert _ _)).ne_zero
  let a := (inverseSectionIdeal s hp.dual).subschemeι
  let U : W.Opens := ⟨(Set.range a)ᶜ, a.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hU : Set.range t ⊆ (U : Set W) := fun x hx =>
    (hs x (Set.mem_insert_of_mem _ hx)).off hp.dual
  let _ : IsIso (s.over U) := section_frame_off_range s hp.dual hn U disjoint_compl_left
  exact ⟨Unit, inferInstance, fun _ => s,
    section_chain_finite hp (fun _ => s) C () (asIso (s.over U)) rfl hU⟩

end GradedSections
end WP.NefFoundations
