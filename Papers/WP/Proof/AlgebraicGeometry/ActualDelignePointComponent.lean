import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneIrreducibleSupport

/-! Select the normalization component through a smooth rational point and
retain its scheme-theoretic Cartesian point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

open ArbitraryLogarithmic WP.Geometry.Prestable

variable {K : Type} [Field K] {g n k d e r : ℕ}
    (F : StableMarkedCurveFamily (pt K) g n)
local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase F
local notation "q" => F.prestable.projection
local notation "X" => F.prestable.curve

local notation "nv" => actualZariskiLinePowerSections_nonvanishing (opens F) (units F)
local notation "O" => opens F
local notation "U" => units F
local notation "W₀" => W (opens F)
local notation "res" => openCoefficientRestriction

variable (p : pt K ⟶ F.prestable.curve) {m : ℕ} {V T : F.prestable.curve.Opens}
    {i j : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase F).size}

variable (a : pointed F p (r + 1) ⟶ power F 1)


variable [IsReduced F.prestable.curve] [IsNoetherian F.prestable.curve]
    [CharZero K] [IsProper F.prestable.projection]
    (w : Fin (m + 1) ≃ IrreducibleComponent F.prestable.curve) (l : Fin (m + 1))

local notation "o" => IsLocalRing.closedPoint K
local notation "N" => actualIntegralSchemeNormalization (actualReducedCurveComponent (w l))
local notation "ι" => actualReducedCurveComponentι (w l)
local notation "ν" => actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (w l))
abbrev componentMap := (ν) ≫ (ι)
abbrev componentProjection := (ν) ≫ (ι) ≫ q

local notation "v" => componentMap F w l
local notation "π" => componentProjection F w l

theorem lift_component (hs : SmoothAt q (p o)) :
    ∃ j, ∃ y : pt K ⟶ actualIntegralSchemeNormalization (actualReducedCurveComponent (w j)),
      IsPullback y (𝟙 _) (componentMap F w j) p := by
  let f := (actualGenericStalkCoproductMap (X)).fromNormalization
  let b := pullback.snd f p
  let _ : IsIso b := actualNormalization_pullbackSmoothFieldPoint_isIso q p hs
  let u := inv b ≫ pullback.fst f p
  have hu : IsPullback u (𝟙 _) f p := by
    have he : inv b ≫ b = 𝟙 _ := IsIso.inv_hom_id b
    apply IsPullback.of_iso_pullback _ (asIso b).symm rfl he
    refine ⟨?_⟩
    change (inv b ≫ pullback.fst f p) ≫ f = _
    rw [Category.assoc,pullback.condition,← Category.assoc]
    exact congrArg (fun u => u ≫ p) he
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp
    ((actualNormalizationComponentι_iSup_opensRange q w).symm ▸ Opens.mem_top (u o))
  let c := actualNormalizationComponentι q w j
  have hc : Set.range u ⊆ Set.range c := by
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim x (o)]
    exact hj
  let y := IsOpenImmersion.lift c u hc
  have hy : y ≫ c = u := IsOpenImmersion.lift_fac _ _ _
  have hl : IsPullback y (𝟙 _) c u :=
    IsPullback.of_vert_isIso_mono ⟨hy.trans (Category.id_comp _).symm⟩
  refine ⟨j,y,?_⟩
  have he : c ≫ f = componentMap F w j := actualNormalizationComponentι_comp_normalization q w j
  simpa only [Category.id_comp,he] using hl.paste_vert hu

omit [IsReduced F.prestable.curve] [AlgebraicGeometry.IsNoetherian F.prestable.curve] in
theorem component_finite : IsFinite v := by
  let _ := actualIntegralSchemeNormalizationMap_finite ((ι) ≫ q)
  exact inferInstanceAs (IsFinite ((ν) ≫ (ι)))

omit [IsReduced F.prestable.curve] [AlgebraicGeometry.IsNoetherian F.prestable.curve] in
theorem component_range : Set.range v = (w l).val := by
  let _ := actualIntegralSchemeNormalizationMap_surjective ((ι) ≫ q)
  have he : Set.range v = Set.range (ι) := by
    change Set.range ((ι) ∘ (ν)) = _
    rw [Set.range_comp,(ν).surjective.range_eq,Set.image_univ]
  rw [he,actualReducedCurveComponentι,Scheme.IdealSheafData.range_subschemeι]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
