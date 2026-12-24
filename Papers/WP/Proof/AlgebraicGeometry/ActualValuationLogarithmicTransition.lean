import Papers.WP.Proof.AlgebraicGeometry.ActualValuationFrameIntegral

/-! An isomorphism of marked stable generic fibres carries every original
logarithmic frame to a frame without poles at the source Gauss valuation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite IsLocalRing
open KaehlerDifferential

namespace WP.AlgebraicGeometry.MarkedCurves.ValuedLogarithmic

local notation "A" => actualValuationCanonicalFrame
local notation "line" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "M" => actualStableCanonicalModuleLine_arbitraryBase

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
  {K : Type} [Field K] [Algebra V K] [IsFractionRing V K] {g n : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g n)
  (G : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g n)
  {x : G.prestable.curve} (C : ActualStableGaussCentre K G x)

open scoped nonZeroDivisors

local notation "t" => Spec.algebraMap V K

variable (a : cartesianStableFamily F (Spec.algebraMap V K) ≅
      cartesianStableFamily G (Spec.algebraMap V K))
    (s : Spec (CommRingCat.of C.L) ⟶
      (cartesianStableFamily G (Spec.algebraMap V K)).prestable.curve)
    (u : Spec (CommRingCat.of C.B) ⟶ F.prestable.curve)

private abbrev OU {X : Scheme.{0}} (U : X.Opens) := SheafOfModules.unit (X.ringCatSheaf.over U)

set_option maxHeartbeats 460000 in
-- Propagate along the two ground changes and the actual marked isomorphism of total schemes.
omit [IsDomain V] [ValuationRing V] in
private theorem propagate (τ : Reader (N G t s)) (z : C.L)
    (h : Identifies (generic C) τ z F (targetPoint F G t a s) (bf F G t a s)) :
    Identifies (generic C) τ z G (sourcePoint G t s) (bg G t s) := by
  let FK := cartesianStableFamily F t
  let GK := cartesianStableFamily G t
  let p := pullback.fst F.prestable.projection t
  let q := pullback.fst G.prestable.projection t
  let m := a.inv.iso.hom
  let r := s ≫ m
  let _ : IsPreimmersion t := IsPreimmersion.of_isLocalization V⁰
  let _ : IsAffineHom p := MorphismProperty.pullback_fst _ _ (inferInstanceAs (IsAffineHom t))
  let _ : IsAffineHom q := MorphismProperty.pullback_fst _ _ (inferInstanceAs (IsAffineHom t))
  let _ : FormallyUnramified p :=
    MorphismProperty.pullback_fst _ _ (inferInstanceAs (FormallyUnramified t))
  let _ : IsIso m := by unfold m; infer_instance
  let w := Iso.refl (N G t s)
  let bF := actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase F t
  let bG := actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase G t
  let bm := actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase
    (F := FK) (H := GK) a.inv
  have hF := identifies_comp (generic C) τ z F FK p bF r (beta F G t a s)
    (preserves_baseChange F K)
  have hG := identifies_comp (generic C) τ z FK GK m bm s w
    (preserves_familyIso FK GK a.inv)
  have h0 := identifies_before (generic C) τ z G GK q bG s w (preserves_baseChange G K)
  intro y W i e
  exact h0 (hG (hF h)) (x := y) W i e

set_option maxRecDepth 4000 in
set_option maxHeartbeats 670000 in
-- The source chart and lifted target chart use their prescribed original affine frames.
/-- In any prescribed pair of logarithmic frames defined at the two centres,
the target-to-source coefficient lies in the source valuation ring. -/
theorem integralTransition
    (hs : sourcePoint G t s = Spec.algebraMap C.B C.L ≫ C.b)
    (hu : u ≫ F.prestable.projection = Spec.algebraMap V C.B)
    (hm : Spec.algebraMap C.B C.L ≫ u = targetPoint F G t a s)
    {ι κ : Type} (OG : ι → G.prestable.curve.Opens)
    (EG : ∀ i, (line G).over (OG i) ≅ OU (OG i)) (hG : iSup OG = ⊤)
    (OF : κ → F.prestable.curve.Opens)
    (EF : ∀ j, (line F).over (OF j) ≅ OU (OF j)) (hF : iSup OF = ⊤)
    (i : ι) (j : κ) (hi : x ∈ OG i) (hj : u (closedPoint C.B) ∈ OF j)
    (hI : ⊤ ≤ (sourcePoint G t s) ⁻¹ᵁ OG i)
    (hJ : ⊤ ≤ (targetPoint F G t a s) ⁻¹ᵁ OF j) :
    let I := actualRankOneFrame_pullback OG EG (sourcePoint G t s) (bg G t s) hG i
    let J := actualRankOneFrame_pullback OF EF (targetPoint F G t a s) (bf F G t a s) hF j
    (Scheme.ΓSpecIso (CommRingCat.of C.L)).hom
      (actualOpenFrameSections I hI ((actualOpenFrameSections J hJ).symm 1)) ∈
      (algebraMap C.B C.L).range := by
  intro I J
  have hm' : Spec.algebraMap C.B C.L ≫ u =
      s ≫ a.inv.iso.hom ≫ pullback.fst F.prestable.projection t :=
    hm.trans (Category.assoc _ _ _)
  let _ : Flat (Spec.algebraMap C.B C.L ≫ u) :=
    actualGenericMap_flat G.prestable.projection F.prestable.projection a.inv.iso.hom
      C.b s u hs hm'
  let _ : SurjectiveOnStalks (Spec.algebraMap C.B C.L ≫ u) :=
    actualGenericMap_surjectiveOnStalks G.prestable.projection F.prestable.projection
      a.inv.iso.hom C.b s u hs hm'
  obtain ⟨z,hz⟩ := integral_on_target F C u (targetPoint F G t a s) (bf F G t a s)
    hu hm OF EF hF j hj hJ
  exact frame_integral C (sourcePoint G t s) (bg G t s) hs.symm OG EG hG i hi hI J hJ z
    (propagate F G C a s (readout J hJ) _ hz)

end WP.AlgebraicGeometry.MarkedCurves.ValuedLogarithmic
