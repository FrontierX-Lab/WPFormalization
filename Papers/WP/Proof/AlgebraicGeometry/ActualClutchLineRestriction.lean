import Papers.WP.Proof.AlgebraicGeometry.ActualClutchPointOrLine

/-! An exceptional line through the removed mark lies on the retained side. -/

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

theorem line_factor (i : X ⟶ U) (b : T ⟶ U) [IsClosedImmersion i] [IsClosedImmersion b]
    (hc : Set.range i ∪ Set.range b = Set.univ)
    (j : L ⟶ U) (z : pt K ⟶ L) (hz : (z ≫ j) (IsLocalRing.closedPoint K) ∉ Set.range b) :
    ∃ l : L ⟶ X, l ≫ i = j := by
  let _ : IsIntegral L := ProjectiveLineGeometry.projectiveLine_integral K
  have hd : Dense (j ⁻¹' (Set.range b)ᶜ) :=
    (b.isClosedEmbedding.isClosed_range.isOpen_compl.preimage j.continuous).dense
      ⟨z (IsLocalRing.closedPoint K),hz⟩
  have he : j ⁻¹' (Set.range b)ᶜ ⊆ j ⁻¹' Set.range i := by
    intro u hu
    have h : j u ∈ Set.range i ∪ Set.range b := hc.symm ▸ Set.mem_univ _
    exact h.resolve_right hu
  have hv := closure_minimal he (i.isClosedEmbedding.isClosed_range.preimage j.continuous)
  let v := pullback.fst j i
  let _ : Surjective v := by
    constructor
    intro u
    obtain ⟨x,hx⟩ := hv (hd u)
    obtain ⟨w,hw,_⟩ := Scheme.exists_preimage_of_isPullback
      (IsPullback.of_hasPullback j i) u x hx.symm
    exact ⟨w,hw⟩
  let _ : IsIso v := isIso_of_isClosedImmersion_of_surjective v
  exact ⟨inv v ≫ pullback.snd j i, by
    rw [Category.assoc,← pullback.condition, IsIso.inv_hom_id_assoc]⟩

theorem PointOrLine.restrict {f : X ⟶ Y} {k : U ⟶ V} {a : pt K ⟶ X}
    (i : X ⟶ U) (l : Y ⟶ V) [Mono i] [Mono l] (hf : f ≫ l = i ≫ k)
    (h : PointOrLine k (a ≫ i))
    (hj : ∀ (j : L ⟶ U) (z : pt K ⟶ L), z ≫ j = a ≫ i → ∃ m : L ⟶ X, m ≫ i = j) :
    PointOrLine f a := by
  have he : (a ≫ i) ≫ k = (a ≫ f) ≫ l := by rw [Category.assoc,← hf,Category.assoc]
  rcases h with h|⟨j,h⟩
  · exact Or.inl (pullback_of_subcurve hf (he ▸ h))
  have hp : a ≫ i ≫ k = 𝟙 _ ≫ (a ≫ i) ≫ k := by rw [Category.id_comp,Category.assoc]
  let z := h.lift (a ≫ i) (𝟙 _) ((Category.assoc _ _ _).trans hp)
  obtain ⟨m,hm⟩ := hj j z (h.lift_fst _ _ _)
  refine Or.inr ⟨m,pullback_of_subcurve hf ?_⟩
  rw [hm,← he]
  exact h

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
