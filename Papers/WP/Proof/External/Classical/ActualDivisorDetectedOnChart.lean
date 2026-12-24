import Papers.WP.Proof.External.Classical.ActualAffineTwistedSectionSurjection

/-! A generated line admits a divisor whose sections are detected
on a prescribed nonempty open, even when the base is a curve. -/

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


theorem detects_contained (t : T ⟶ W) (h : Set.range t ⊆ (U : Set W)) :
    Detects U (directUnit t) := by
  intro V
  let j : t ⁻¹ᵁ (V ⊓ U) ⟶ t ⁻¹ᵁ V := homOfLE (fun _ hx => hx.1)
  let k : t ⁻¹ᵁ V ⟶ t ⁻¹ᵁ (V ⊓ U) := homOfLE (fun x hx => ⟨hx, h ⟨x, rfl⟩⟩)
  let _ : IsIso j := ⟨k, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  exact (ConcreteCategory.bijective_of_isIso (T.presheaf.map j.op)).injective

variable [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]

theorem detected_divisor (hg : HasGeneratedCharts q F) (U : W.Opens) [Nonempty U] :
    ∃ (T : Scheme.{0}) (t : T ⟶ W), IsClosedImmersion t ∧ Nonempty (F ≅ ideal t) ∧
      Detects U (directUnit t) := by
  let x := genericPoint W
  have hx : x ∈ U := ((genericPoint_spec W).mem_open_set_iff U.isOpen).mpr
    (by simpa using (inferInstance : Nonempty U))
  by_cases hd : 1 < topologicalKrullDim W
  · let _ : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian q
    let _ : CompactSpace ↥W := QuasiCompact.compactSpace_of_compactSpace q
    let _ : AlgebraicGeometry.IsNoetherian W := ⟨⟩
    obtain ⟨B, hb, hi⟩ := hg.independent hd
    have hB : x ∈ B.val := ((genericPoint_spec W).mem_open_set_iff B.val.isOpen).mpr
      (by simpa using hb)
    obtain ⟨V, hv, hvx, hvu⟩ := exists_isAffineOpen_mem_and_subset
      (U := U ⊓ B.val) (x := x) ⟨hx, hB⟩
    let _ : Nonempty V := ⟨⟨x, hvx⟩⟩
    have ha := hi.shrink (hvu.trans inf_le_right)
    let hf := hg.cover.frames
    obtain ⟨S, hs, hc⟩ := finite_tests_for_prime_chart hf ⟨V, hv⟩ x hvx
    obtain ⟨s, hy, hp⟩ := ha.avoiding hv hg.cover.generated (hs.insert x)
    let t := (inverseSectionIdeal s hf).subschemeι
    let _ := hc s (fun z hz => hy z (Set.mem_insert_of_mem _ hz)) hp
    have he : (t.ker.ideal ⟨V, hv⟩).IsPrime := by
      rw [show t.ker = inverseSectionIdeal s hf from Scheme.IdealSheafData.ker_subschemeι _]
      exact hp
    let _ := integral_open_of_prime t ⟨V, hv⟩ he
    obtain ⟨z, hz⟩ := Classical.choice (inferInstance : Nonempty (t ⁻¹ᵁ V).toScheme)
    exact ⟨_, t, inferInstance, ⟨inverseSectionIdealIso s hf (hy x (Set.mem_insert _ _)).ne_zero⟩,
      detects_closed t ⟨⟨z, (hvu hz).1⟩⟩⟩
  · obtain ⟨T, t, ht, e, _, hv⟩ := exists_moving_divisor_in_chart (q := q)
      hg.cover.frames hg.cover.generated (𝟙 W) (le_of_not_gt hd) U x hx
    exact ⟨T, t, ht, e, detects_contained t (fun y hy => hv ⟨⟨y, rfl⟩, hy⟩)⟩

end GradedSections
end WP.NefFoundations
