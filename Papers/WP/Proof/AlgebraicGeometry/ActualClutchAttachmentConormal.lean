import Papers.WP.Proof.AlgebraicGeometry.ActualClutchConormalOverOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchAttachmentPointUnique

/-! Conormal lines at sections of an attached piece disjoint from the attaching section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open WP.Geometry.Prestable StableMarkedFamilyOver

local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "M" => StableMarkedFamilyOver (pt ℂ)

variable {S T X Y U V : Scheme.{0}} {g n : ℕ}

open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints

variable {K : Type} [Field K] {W Z : Scheme.{0}}
local notation "L" => projectiveLine K
local notation "π" => NonzeroProjectiveLine.lineStructureMorphism K


open TopologicalSpace WP.Geometry.ComponentStability WP.AlgebraicGeometry.CurveGenus
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange

local notation "P" => Scheme.Modules.pullback

open SepTree.Cutting

theorem attachment_open_conormal [IsReduced X]
    {s : S ⟶ Y} {b : S ⟶ Z} {i : Y ⟶ X} {j : Z ⟶ X}
    [IsClosedImmersion i] [IsClosedImmersion j]
    (H : IsPullback s b i j) (hc : Set.range i ∪ Set.range j = Set.univ)
    (σ : S ⟶ X) (v : S ⟶ Z)
    (hv : v ≫ j = σ) (hd : Disjoint (Set.range v) (Set.range b)) :
    ∃ B : X.Opens, IsIso (j ∣_ B) ∧ ∀ t, σ t ∈ B := by
  let B : X.Opens := ⟨(Set.range i)ᶜ,i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let _ : Surjective (j ∣_ B) := by
    constructor
    intro y
    have h : y.val ∈ Set.range i ∪ Set.range j := hc.symm ▸ Set.mem_univ _
    obtain ⟨x,hx⟩ := h.resolve_left y.property
    let w : (j ⁻¹ᵁ B).toScheme := ⟨x,show j x ∈ B from hx.symm ▸ y.property⟩
    refine ⟨w,Subtype.ext ?_⟩
    change ((j ∣_ B) ≫ B.ι) w = _
    rw [morphismRestrict_ι]
    exact hx
  refine ⟨B,isIso_of_isClosedImmersion_of_surjective _,?_⟩
  intro t
  rintro ⟨y,hy⟩
  have e : i y = j (v t) := by
    rw [← Scheme.Hom.comp_apply,hv]
    exact hy
  obtain ⟨z,_,hz⟩ := Scheme.exists_preimage_of_isPullback H y (v t) e
  exact Set.disjoint_left.mp hd (Set.mem_range_self t) ⟨z,hz⟩

theorem attachment_conormal_iso [IsReduced X]
    {s : S ⟶ Y} {b : S ⟶ Z} {i : Y ⟶ X} {j : Z ⟶ X}
    [IsClosedImmersion i] [IsClosedImmersion j]
    (H : IsPullback s b i j) (hc : Set.range i ∪ Set.range j = Set.univ)
    (σ : S ⟶ X) [IsClosedImmersion σ] (v : S ⟶ Z)
    (hv : v ≫ j = σ) (hd : Disjoint (Set.range v) (Set.range b)) :
    IsIso (conormalMap σ v j (𝟙 _) (hv.trans (Category.id_comp _).symm)) := by
  let _ : IsClosedImmersion v := by
    let _ : IsClosedImmersion (v ≫ j) := by rw [hv]; infer_instance
    exact IsClosedImmersion.of_comp v j
  obtain ⟨B,hB,hm⟩ := attachment_open_conormal H hc σ v hv hd
  have hn := conormal_over_open v σ j hv B (𝟙 _) hm
  let α := Scheme.Modules.pullbackId S
  let a := conormalMap σ v j (𝟙 _) (hv.trans (Category.id_comp _).symm)
  let _ : IsIso (α.hom.app _ ≫ a) := by
    change IsIso (α.hom.app _ ≫ (𝟭 S.Modules).map a)
    rw [← α.hom.naturality]
    infer_instance
  exact IsIso.of_isIso_comp_left (α.hom.app _) a

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
