import Papers.WP.Proof.AlgebraicGeometry.ActualClutchCollisionAttachment
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchNoncollisionOpen

/-! The third point is intrinsic even when the two contractions have different targets. -/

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

theorem attachment_range_subset {s : S ⟶ Y} {b : S ⟶ U} {i : Y ⟶ X} {j : U ⟶ X}
    (H : IsPullback s b i j) (hd : Dense (Set.range s)ᶜ)
    (i' : Z ⟶ X) [IsClosedImmersion i'] (hc : Set.range i' ∪ Set.range j = Set.univ) :
    Set.range i ⊆ Set.range i' := by
  have hs : (Set.range s)ᶜ ⊆ i ⁻¹' Set.range i' := by
    intro y hy
    have hv : i y ∈ Set.range i' ∪ Set.range j := hc.symm ▸ Set.mem_univ _
    apply hv.resolve_right
    rintro ⟨a,ha⟩
    obtain ⟨w,hw,_⟩ := Scheme.exists_preimage_of_isPullback H y a ha.symm
    exact hy ⟨w,hw⟩
  have ht := closure_minimal hs (i'.isClosedEmbedding.isClosed_range.preimage i.continuous)
  rintro _ ⟨y,rfl⟩
  exact ht (hd y)

theorem attachment_point_unique
    (p : X ⟶ pt K) {s : pt K ⟶ Y} {s' : pt K ⟶ Z} {b b' : pt K ⟶ L}
    {i : Y ⟶ X} {i' : Z ⟶ X} [IsClosedImmersion i'] {j j' : L ⟶ X}
    (H : IsPullback s b i j) (H' : IsPullback s' b' i' j')
    (hd : Dense (Set.range s)ᶜ) (hc : Set.range i' ∪ Set.range j' = Set.univ)
    (hj : j ≫ p = π) (hj' : j' ≫ p = π) (hb : b ≫ π = 𝟙 _) (hb' : b' ≫ π = 𝟙 _)
    (e : L ≅ L) (he : e.hom ≫ j' = j) :
    b ≫ e.hom = b' := by
  have hr : Set.range j = Set.range j' := by
    rw [← he]
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨e.hom w,rfl⟩
    rintro ⟨w,rfl⟩
    obtain ⟨a,rfl⟩ := e.hom.surjective w
    exact ⟨a,rfl⟩
  rw [← hr] at hc
  have hi := attachment_range_subset H hd i' hc
  have ha : (b ≫ e.hom) ≫ π = 𝟙 _ := by
    rw [Category.assoc, ← hj', ← Category.assoc e.hom, he, hj, hb]
  let _ : IsProper π := WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  let w := IsLocalRing.closedPoint K
  by_contra hn
  have hne : 𝟙 (pt K) ≫ b' ≠ 𝟙 _ ≫ b ≫ e.hom := by
    rw [Category.id_comp, Category.id_comp]
    exact Ne.symm hn
  apply avoid_mark π b' (b ≫ e.hom) hb' ha (𝟙 _) hne w
  obtain ⟨z,hz⟩ := hi (Set.mem_range_self (s w))
  have hy : i' z = j' ((b ≫ e.hom) w) := by
    rw [hz, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Category.assoc, he, H.w]
  obtain ⟨t,_,ht⟩ := Scheme.exists_preimage_of_isPullback H' z _ hy
  exact ⟨t,ht⟩

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
