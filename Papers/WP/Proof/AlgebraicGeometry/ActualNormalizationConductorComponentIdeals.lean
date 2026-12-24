import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentConductorLine
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizationClopenPowerCover
import Papers.WP.Proof.AlgebraicGeometry.ActualFramedLineGlueFromOpenPullbacks
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenChartPullbackIntersection
import Papers.WP.Proof.Geometry.ActualSingleKernelComparisonFrames

/-! The actual conductor ideal of the whole normalization and its
restriction to the original open and closed normalized components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.LineFrame

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X]
  (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)

private abbrev C := (actualGenericStalkCoproductMap X).normalization
private abbrev f := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev N (j : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev k (j : Fin (n + 1)) := actualNormalizationComponentι q e j
private abbrev E := actualGenericStalkNormalization_componentsIso e q

/-- The actual inverse image of the original reduced singular locus
on the whole normalization. -/
abbrev actualNormalizationConductor := pullback (f (X := X)) (actualNodalSingularι q)

/-- The conductor's genuine closed immersion into the whole normalization. -/
abbrev actualNormalizationConductorι : actualNormalizationConductor q ⟶ C (X := X) :=
  pullback.fst (f (X := X)) (actualNodalSingularι q)

/-- The ideal module of the actual conductor of the whole normalization. -/
abbrev actualNormalizationConductorIdealModule : (C (X := X)).Modules :=
  ideal (actualNormalizationConductorι q)

private abbrev g (j : Fin (n + 1)) : actualNormalizedComponentConductor q e j ⟶
    actualNormalizationConductor q :=
  pullback.snd (Sigma.ι (N e) j) (actualNormalizationConductorι q ≫ (E q e).hom)

set_option maxHeartbeats 1850000 in
-- Remove the literal coproduct isomorphism from the existing original component pullback.
private theorem actualComponentConductorSquare (j : Fin (n + 1)) :
    IsPullback (actualNormalizedComponentConductorι q e j) (g q e j) (k q e j)
      (actualNormalizationConductorι q) := by
  let s := Sigma.ι (N e) j
  let d := actualNormalizationConductorι q
  let a := (E q e).hom
  let z := (E q e).inv
  have H : IsPullback (actualNormalizedComponentConductorι q e j) (g q e j) s (d ≫ a) :=
    IsPullback.of_hasPullback s (d ≫ a)
  have h : (d ≫ a) ≫ z = d := by simp [a, z]
  exact H.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (E q e).symm
    (by simp) (by simp) (by rw [Iso.refl_hom, Category.id_comp]; rfl)
    (by rw [Iso.refl_hom, Category.id_comp]; exact h)

/-- The genuine pullback of the whole conductor ideal to an open and
closed normalized component is its original component conductor ideal. -/
def actualNormalizationConductorIdeal_componentIso (j : Fin (n + 1)) :
    (Scheme.Modules.pullback (k q e j)).obj (actualNormalizationConductorIdealModule q) ≅
      actualNormalizedComponentConductorIdealModule q e j := by
  let d := actualNormalizationConductorι q
  let t := actualNormalizedComponentConductorι q e j
  let H := actualComponentConductorSquare q e j
  let β := beta d t (k q e j) (g q e j) H.w
  let : IsIso β := openBeta_isIso d t (k q e j) (g q e j) H.w H
  exact asIso β

set_option maxRecDepth 2600 in
set_option maxHeartbeats 3400000 in
-- Carry the original affine conductor frame through its actual open image in the normalization.
include e in
/-- The whole conductor ideal has a genuine unit frame around every
point of the original normalization. -/
theorem actualNormalizationConductorIdeal_rankOneFrames
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) (x : C (X := X)) :
    ∃ U : (C (X := X)).Opens, x ∈ U ∧ Nonempty
      ((actualNormalizationConductorIdealModule q).over U ≅ (unit (C (X := X))).over U) := by
  let C₀ := C (X := X)
  let I := actualNormalizationConductorIdealModule q
  let P := unit C₀
  let V := fun j ↦ (k q e j).opensRange
  have hc : iSup V = ⊤ := actualNormalizationComponentι_iSup_opensRange q e
  have hx : x ∈ iSup V := hc.symm ▸ Opens.mem_top x
  obtain ⟨j, y, hy⟩ := Opens.mem_iSup.mp hx
  obtain ⟨U, hU, ⟨a⟩⟩ := actualNormalizedComponentConductorIdealModule_rankOneFrames q e j hNodal hDim y
  let j₀ := U.val.ι
  let j₁ := k q e j
  let j₂ := j₀ ≫ j₁
  let I₁ := actualNormalizedComponentConductorIdealModule q e j
  let b : (Scheme.Modules.pullback j₂).obj I ≅ unit U.val.toScheme :=
    ((Scheme.Modules.pullbackComp j₀ j₁).app I).symm ≪≫
      (Scheme.Modules.pullback j₀).mapIso (actualNormalizationConductorIdeal_componentIso q e j) ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback j₀).app I₁).symm ≪≫ a
  let c : (Scheme.Modules.pullback j₂).obj I ≅ (Scheme.Modules.pullback j₂).obj P :=
    b ≪≫ (unitPullbackIso j₂).symm
  let W := j₂.opensRange
  refine ⟨W, ⟨⟨y, hU⟩, hy⟩, ⟨?_⟩⟩
  exact actualOpenPullbackIsoToOver I P W (actualOpenChartPullbackIso j₂ c)

set_option maxHeartbeats 2150000 in
-- Use the whole conductor's actual unit frames in the standard Hom comparison.
include e in
/-- Every inverse image of the whole conductor twist uses its original
Hom comparison. -/
theorem actualNormalizationConductor_homComparison_isIso
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
    {Y : Scheme.{0}} (u : Y ⟶ C (X := X)) (M : (C (X := X)).Modules) :
    IsIso (comparison u (actualNormalizationConductorIdealModule q) M) := by
  classical
  choose U hU a using fun x : C (X := X) ↦
    actualNormalizationConductorIdeal_rankOneFrames q e hNodal hDim x
  have hCover : iSup U = ⊤ := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hU x⟩
  exact comparison_isIso_of_unit_frames (C (X := X)) (actualNormalizationConductorIdealModule q) M u
    U hCover (fun x ↦ (a x).some)

end WP.AlgebraicGeometry.MarkedCurves
