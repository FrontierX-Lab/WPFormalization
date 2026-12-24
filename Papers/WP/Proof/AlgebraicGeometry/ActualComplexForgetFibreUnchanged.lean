import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreNoTail
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreFresh

/-! Off the old markings, the curve of a lift of a smooth fibre is unchanged. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
local notation "L" => projectiveLine ℂ
local notation "π" => lineStructureMorphism ℂ

theorem noetherian (F : StableMarkedCurveFamily k g n) : IsNoetherian F.prestable.curve := by
  let _ := F.prestable.proper
  let _ := LocallyOfFiniteType.isLocallyNoetherian F.prestable.projection
  let _ := QuasiCompact.compactSpace_of_compactSpace F.prestable.projection
  exact ⟨⟩

namespace Lift

variable {hr : 2 < 2 * g + n} {F : StableMarkedCurveFamily k g n} (B : Lift hr F)

theorem old_mark_section (h : ∀ t, B.point ≠ F.prestable.marks t)
    (i : F.prestable.curve ⟶ B.source.prestable.curve) (hi : i ≫ B.contract = 𝟙 _)
    (t : Fin n) : B.source.prestable.marks t.succ = F.prestable.marks t ≫ i := by
  let _ := F.prestable.proper
  apply B.away
  · rw [B.marks,Category.assoc,hi,Category.comp_id]
  intro w
  rw [← Scheme.Hom.comp_apply,B.marks]
  exact avoid_mark F.prestable.projection B.point _ B.section_eq
    (F.prestable.section_eq t) (𝟙 k) (by simpa using h t) w

theorem point_fibre (h : ∀ t, B.point ≠ F.prestable.marks t)
    (i : F.prestable.curve ⟶ B.source.prestable.curve) (hi : i ≫ B.contract = 𝟙 _)
    [IsClosedImmersion i] (hd : Dense (Set.range B.point)ᶜ) [IsClosedImmersion B.point] :
    IsPullback (B.source.prestable.marks 0) (𝟙 _) B.contract B.point := by
  rcases B.point_line with H|⟨j,H⟩
  · exact H
  change IsPullback j π B.contract B.point at H
  let _ : IsClosedImmersion j := MorphismProperty.of_isPullback H.flip inferInstance
  let u := H.lift (B.source.prestable.marks 0) (𝟙 _) (Category.id_comp _).symm
  have hu : u ≫ π = 𝟙 _ := H.lift_snd _ _ _
  have hm : u ≫ j = B.source.prestable.marks 0 := H.lift_fst _ _ _
  obtain ⟨b,hb,hJ,hc⟩ := B.away.attach i hi j π H
  have hj : j ≫ B.source.prestable.projection = π := by
    rw [← B.over_base,← Category.assoc,H.w,Category.assoc,B.section_eq,Category.comp_id]
  have hne : u ≠ b := avoids_attachment B.source
    (B.A.family.prestable.geometricFibres ℂ B.x).dimension j (nontrivial_line j) i
    B.point b hJ hd 0 u hm
  exact (impossible_tail (a := B.source.prestable.marks) (pushout_of_cover hJ hc)
    hj hu hb hne hm (fun t => ⟨_,B.old_mark_section h i hi t⟩)
    (B.A.family.stable ℂ B.x)).elim

theorem unchanged [Smooth F.prestable.projection] (h : ∀ t, B.point ≠ F.prestable.marks t) :
    IsIso B.contract := by
  let G := (Fresh.ofPoint F B.point B.section_eq h).family
  let _ : IsReduced G.prestable.curve := chart_reduced G
  let _ := noetherian G
  let _ : IsClosedImmersion B.point := stableMarked_section_isClosedImmersion G 0
  obtain ⟨i,hi,hi'⟩ := Away.section_at_mark G 0 B.contract B.away
  have H := B.point_fibre h i hi (stable_mark_dense G 0)
  obtain ⟨b,hb,hJ,hc⟩ := B.away.attach i hi _ _ H
  rw [Category.comp_id] at hb
  have he : B.point ≫ i = B.source.prestable.marks 0 := by
    rw [hJ.w,hb,Category.id_comp]
  have _ : Surjective i := by
    constructor
    intro x
    rcases (Set.eq_univ_iff_forall.mp hc x) with H|⟨z,rfl⟩
    · exact H
    exact ⟨B.point z,congrArg (fun f : k ⟶ B.source.prestable.curve => f z) he⟩
  let _ : IsIso i := isIso_of_isClosedImmersion_of_surjective i
  rw [show B.contract = inv i from (IsIso.eq_inv_of_hom_inv_id hi)]
  infer_instance

end Lift

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
