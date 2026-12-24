import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationCoefficient

/-! Integral target frames for the comparison of two distinct marking sets. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback
open WP.AlgebraicGeometry.CurveGenus
open ValuedLogarithmic IsLocalRing Opposite
open TensorProduct KaehlerDifferential
open scoped nonZeroDivisors TensorProduct

local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Valuation
local notation "A" => actualValuationCanonicalFrame
local notation "line" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "M" => actualStableCanonicalModuleLine_arbitraryBase

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
  {K : Type} [Field K] [Algebra V K] [IsFractionRing V K] {g m n : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g m)
  {G : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g n}
  {x : G.prestable.curve} (C : ActualStableGaussCentre K G x)

omit [IsDomain V] [ValuationRing V] in
private theorem separated : F.prestable.curve.IsSeparated := by
  let := F.prestable.proper
  refine ⟨?_⟩
  rw [← terminal.comp_from F.prestable.projection]
  infer_instance


variable {N : (Spec (CommRingCat.of C.L)).Modules}
    (a : Spec (CommRingCat.of C.B) ⟶ F.prestable.curve)
    (f : Spec (CommRingCat.of C.L) ⟶ F.prestable.curve)
    (b : (Scheme.Modules.pullback f).obj (line F) ≅ N)

omit [IsDomain V] [ValuationRing V] [IsFractionRing V K] in
private theorem genericPoint_value (hf : Spec.algebraMap C.B C.L ≫ a = f)
    (W : F.prestable.curve.affineOpens) (e : a ⁻¹ᵁ W.val = ⊤) (e' : f ⁻¹ᵁ W.val = ⊤)
    (r : Γ(F.prestable.curve,W.val)) :
    affineTargetSectionMap f e' r = algebraMap C.B C.L (affineTargetSectionMap a e r) := by
  have h : affineTargetSectionMap f e' = affineTargetSectionMap a e ≫
      CommRingCat.ofHom (algebraMap C.B C.L) := by
    apply Spec.map_injective
    apply (cancel_mono W.property.fromSpec).mp
    rw [Spec.map_comp,Category.assoc,specMap_affineTargetSectionMap,specMap_affineTargetSectionMap]
    exact hf.symm
  exact ConcreteCategory.congr_hom h r

private abbrev OU {X : Scheme.{0}} (U : X.Opens) := SheafOfModules.unit (X.ringCatSheaf.over U)

omit [IsDomain V] [ValuationRing V] in
private theorem equation {y : F.prestable.curve} (W : F.prestable.curve.affineOpens)
    (i : W.val ≤ (A F y).originalOpen) (t : Γ(F.prestable.curve,W.val))
    (ht : (actualStableMarkingDivisorIdeal F).ideal W = Ideal.span {t})
    (hr : t ∈ nonZeroDivisorsRight Γ(F.prestable.curve,W.val))
    {U : F.prestable.curve.Opens} (E : (line F).over U ≅ OU U) (k : W.val ≤ U) :
    ∃ u : Γ(F.prestable.curve,W.val), IsUnit u ∧ ∀ r,
      actualOpenFrameSections E k (differential F W i r) =
        u * (t * actualValuationFrameDerivative F W i r) := by
  let := separated F
  let e := actualCanonicalModuleAtlasLine_sectionFrame (A F) i
  obtain ⟨u,hu,h⟩ := actualLogarithmicInclusion_coefficient F W t ht hr (M F) e
    (actualOpenFrameSections E k)
  refine ⟨u,hu,fun r => ?_⟩
  let v := actualValuationAtlasDerivative (A F) W.property i r
  have he : e v = actualValuationFrameDerivative F W i r :=
    actualValuationAtlasDerivative_readout (A F) W.property i r
  exact (h v).trans (congrArg (fun z => u * (t * z)) he)

variable [Flat (Spec.algebraMap C.B C.L ≫ a)] [SurjectiveOnStalks (Spec.algebraMap C.B C.L ≫ a)]

set_option maxHeartbeats 2200000 in
-- Evaluate the chosen frame using the actual Cartier equation and the Gauss comparison.
/-- The coefficient in any prescribed logarithmic frame is integral. -/
theorem integral_on_target (ha : a ≫ F.prestable.projection = Spec.algebraMap V C.B)
    (hf : Spec.algebraMap C.B C.L ≫ a = f)
    {ι : Type} (O : ι → F.prestable.curve.Opens)
    (E : ∀ i, (line F).over (O i) ≅ OU (O i)) (hO : iSup O = ⊤)
    (i : ι) (hi : a (closedPoint C.B) ∈ O i) (h : ⊤ ≤ f ⁻¹ᵁ O i) :
    ∃ z : C.B, Identifies (generic C)
      (readout (actualRankOneFrame_pullback O E f b hO i) h)
      (algebraMap C.B C.L z) F f b := by
  obtain ⟨W,t,j,e,k,ht,hr,_,z,_,hd,_⟩ := coefficient F C a ha hi
  obtain ⟨u,hu,he⟩ := equation F W j t ht hr (E i) k
  let φ := (affineTargetSectionMap a e).hom
  obtain ⟨w,hw⟩ := (hu.map φ).exists_left_inv
  have e' : f ⁻¹ᵁ W.val = ⊤ := by
    rw [← hf]
    change Spec.algebraMap C.B C.L ⁻¹ᵁ (a ⁻¹ᵁ W.val) = ⊤
    rw [e]
    rfl
  refine ⟨z * w,identifies_of_chart _ _ _ F f b W j e' ?_⟩
  intro r
  rw [readout_pullback f b O E hO k e',he,
    genericPoint_value F C a f hf W e e',generic_apply,genericPoint_value F C a f hf W e e']
  rw [← map_mul]
  apply congrArg (algebraMap C.B C.L)
  refine (hd r).trans ?_
  change z * φ _ = z * w * φ (u * _)
  rw [map_mul φ u,← mul_assoc,mul_assoc z w,hw,mul_one]

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
