import Papers.WP.Proof.External.Classical.ActualChartMultiplication

/-! A hyperplane frame on a chart containing a finite scheme trivializes its restriction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations.NativeCuts


open WP.Geometry.ModuleHomSheaf.LineFrame

variable {T : Scheme.{0}} {L : T.Modules} {U : T.Opens}
    (e : (lineDual L).over U ≅ (unit T).over U)

local notation "P" => powerStep L
local notation "N" => lineStep L

variable {K : Type} [Field K] {q : T ⟶ Spec (CommRingCat.of K)}
    (C : SurfacePointCut q)

private theorem finite_disjoint_subsingleton (V : T.Opens)
    (h : ∀ z : C.terminal, C.i z ∉ V) : Subsingleton Γ(pointSheaf C, V) := by
  constructor
  intro x y
  let A := structureAb C.terminal
  apply TopCat.Presheaf.IsSheaf.section_ext A.property (U := op (C.i ⁻¹ᵁ V))
  intro z hz
  exact (h z hz).elim

private theorem finite_disjoint_bijective (V : T.Opens)
    (h : ∀ z : C.terminal, C.i z ∉ V) (d : (N).obj (pointSheaf C) ≅ pointSheaf C)
    (p : lineDual L ⟶ unit T) :
    Function.Bijective (Scheme.Modules.Hom.app (mulSection p (pointSheaf C)) V) := by
  let _ := finite_disjoint_subsingleton C V h
  have hi : Function.Injective (Scheme.Modules.Hom.app d.hom V) :=
    app_injective ((SheafOfModules.toSheaf T.ringCatSheaf).map d.hom) V
  let _ := hi.subsingleton
  exact ⟨Function.injective_of_subsingleton _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

set_option maxHeartbeats 900000 in
-- The local test uses the original sheaf after forgetting its ring action.
/-- No reducedness or splitting over the field is used. A single chart
containing the support sees the entire finite scheme. -/
theorem finite_frame_isIso (p : lineDual L ⟶ unit T) (hp : p.over U = e.hom)
    (hC : Set.range C.i ⊆ (U : Set T)) (d : (N).obj (pointSheaf C) ≅ pointSheaf C) :
    IsIso (mulSection p (pointSheaf C)) := by
  let I := {V : T.Opens // V ≤ U ∨ ∀ z : C.terminal, C.i z ∉ V}
  let B (i : I) := i.val
  have hB : Opens.IsBasis (Set.range B) := by
    rw [Opens.isBasis_iff_nbhd]
    intro W x hx
    by_cases h : x ∈ U
    · exact ⟨W ⊓ U, ⟨⟨_, Or.inl inf_le_right⟩, rfl⟩, ⟨hx, h⟩, inf_le_left⟩
    let _ := C.closed
    let V : T.Opens := ⟨(Set.range C.i)ᶜ, C.i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    have hxv : x ∈ V := fun hx => h (hC hx)
    exact ⟨W ⊓ V, ⟨⟨W ⊓ V, Or.inr fun z hz => hz.2 ⟨z, rfl⟩⟩, rfl⟩, ⟨hx, hxv⟩, inf_le_left⟩
  let f := mulSection p (pointSheaf C)
  let A := SheafOfModules.toSheaf T.ringCatSheaf
  have ha : IsIso (A.map f) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis hB
    intro i
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    rcases i.property with hi | hi
    · apply mulSection_bijective (actualOpenFrame_restrict hi e) p (pointSheaf C)
      rw [← restrict_over T p hi, hp]
      rfl
    · exact finite_disjoint_bijective C i.val hi d p
  have hb : IsIso ((Scheme.Modules.toPresheaf T).map f) := by
    change IsIso ((sheafToPresheaf _ AddCommGrpCat).map (A.map f))
    infer_instance
  exact isIso_of_reflects_iso f (Scheme.Modules.toPresheaf T)

end WP.NefFoundations.NativeCuts
