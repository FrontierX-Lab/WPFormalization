import Papers.WP.Proof.Local.GenuineCutModuli.ActualChildMarkedChartSection
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OrbifoldCoveringIntegral
import Papers.WP.Proof.Local.BorderedSource.SliceSource

/-! The fixed original child quotient, with its full finite isotropy
and its same original WP measure, is an actual measured orbit chart. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency.types false

open Set Function MeasureTheory
open scoped ENNReal

namespace WP.V5.Local.BorderedSource.ClassicalBorderedTypeSource

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal

universe u v w
variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  {g n : ℕ} {hs : WP.Stable g n} {S : ClassicalWPTypeSource B g n hs}
  (D : ClassicalBorderedTypeSource S) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)

local notation "P" => S.referencePeripheral
local notation "K" => MappingClass P S.markingGroup
local notation "X" => BorderedWP.MarkedClass P L
local notation "π" => BorderedWP.forgetMarking P L
local notation "e" => D.toOriginal L hL
local notation "μ" => BorderedWP.markedFNMeasure (D.family.coordinates L hL)
local notation "ν" => D.family.measure L hL
local notation "O" => D.family.charts L hL
local notation "α" => D.family.action L hL

/-- Forget the fixed original marking and use the same original moduli point. -/
def originalChildQuotient : X → G.Moduli g n L := e ∘ π

theorem measurable_originalChildQuotient : Measurable (D.originalChildQuotient L hL) :=
  (e).measurable.comp (BorderedWP.measurable_forgetMarking P L)

theorem originalChildQuotient_eq_iff (x y : X) :
    let _ := (α).action
    D.originalChildQuotient L hL x = D.originalChildQuotient L hL y ↔ ∃ k : K, k • x = y := by
  let _ := (α).action
  change e (π x) = e (π y) ↔ _
  rw [(e).injective.eq_iff]
  exact (α).orbit_fibres x y

/-- The original child quotient has its literal full orbit atlas. -/
def originalChildOrbitCharts :
    let _ := (α).action
    MeasuredOrbitCharts K μ (D.originalChildQuotient L hL) (G.wpMeasure g n L) := by
  let _ := (α).action
  exact {
    domain := (O).domain
    stabilizer i := BorderedWP.actualStabilizer P L α ((O).centre i)
    finite := (O).stabilizer_finite
    measurable_domain i := ((O).domain_open i).measurableSet
    measurable_image i := by
      have hImage : (D.originalChildQuotient L hL) '' (O).domain i = (e) '' (π '' (O).domain i) :=
        (Set.image_image (e) π ((O).domain i)).symm
      rw [hImage]
      exact (e).measurableEmbedding.measurableSet_image.mpr ((O).image_measurable i)
    invariant := (O).invariant
    separated := (O).separated
    cover := by
      apply eq_univ_iff_forall.mpr
      intro y
      obtain ⟨z,rfl⟩ := (e).surjective y
      obtain ⟨i,x,hx,hz⟩ := mem_iUnion.mp (eq_univ_iff_forall.mp (O).cover z)
      exact mem_iUnion.mpr ⟨i,x,hx,congrArg e hz⟩
    measure_eq i := by
      have hImage : (D.originalChildQuotient L hL) '' (O).domain i = e '' (π '' (O).domain i) :=
        (Set.image_image e π ((O).domain i)).symm
      rw [hImage,←D.measure_map L hL,Measure.restrict_map (e).measurable
        ((e).measurableEmbedding.measurableSet_image.mpr ((O).image_measurable i)),
        Set.preimage_image_eq _ (e).injective,(O).measure_eq i,
        Measure.map_smul _ (e).measurable.aemeasurable,
        Measure.map_map (e).measurable (BorderedWP.measurable_forgetMarking P L)]
      rfl }

/-- Select one marked lift of each same original WP point in this fibre. -/
theorem exists_measurable_originalChildQuotient_section :
    ∃ σ : G.Moduli g n L → X, Measurable σ ∧ RightInverse σ (D.originalChildQuotient L hL) := by
  obtain ⟨σ,hσ,hRight⟩ := BorderedWP.exists_measurable_mixed_marked_section_of_charts P L α
    (D.family.coordinates L hL) O
  refine ⟨σ ∘ (e).symm,hσ.comp (e).symm.measurable,fun y => ?_⟩
  change e (π (σ ((e).symm y))) = y
  rw [hRight,(e).apply_symm_apply]

end WP.V5.Local.BorderedSource.ClassicalBorderedTypeSource
