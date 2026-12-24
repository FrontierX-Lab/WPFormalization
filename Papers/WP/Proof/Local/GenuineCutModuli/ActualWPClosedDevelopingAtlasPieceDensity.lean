import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPClosedDevelopingChartAreaFormula
import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPHyperbolicDevelopingVolume
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The fixed original compact pieces can be integrated in their original
real coordinates even when one deformed coordinate function needs several local inverses. -/

noncomputable section

namespace WP.V5.GenuineChildCut

open Set MeasureTheory TopologicalSpace
open scoped ENNReal UpperHalfPlane

local notation "E₂" => ℝ × ℝ

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem originalRealChart_symm_image_measurable
    (b : OpenPartialHomeomorph X E₂) {B : Set E₂}
    (hB : MeasurableSet B) (hSub : B ⊆ b.target) : MeasurableSet (b.symm '' B) := by
  let E : b.target ≃ₜ b.source :=
    { toFun := fun y => ⟨b.symm y.val, b.map_target y.property⟩
      invFun := fun x => ⟨b x.val, b.map_source x.property⟩
      left_inv := fun y => Subtype.ext (b.right_inv y.property)
      right_inv := fun x => Subtype.ext (b.left_inv x.property)
      continuous_toFun :=
        (continuousOn_iff_continuous_domRestrict.mp b.symm.continuousOn).subtype_mk _
      continuous_invFun :=
        (continuousOn_iff_continuous_domRestrict.mp b.continuousOn).subtype_mk _ }
  let g : b.target → X := fun y => (E y).val
  have hg : MeasurableEmbedding g :=
    (MeasurableEmbedding.subtype_coe b.open_source.measurableSet).comp
      E.toMeasurableEquiv.measurableEmbedding
  have hImage : b.symm '' B = g '' ((Subtype.val : b.target → E₂) ⁻¹' B) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hSub hy⟩, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.val, hy, rfl⟩
  rw [hImage]
  exact hg.measurableSet_image' (measurable_subtype_coe hB)

/-- The developing measure in one fixed original real chart has the
hyperbolic Jacobian density on any piece covered by genuine local
developing inverses of the same real function. -/
theorem actualWPClosedDevelopingAtlasPieceDensity
    (μ : Measure X)
    (b : OpenPartialHomeomorph X E₂) {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : H × E₂ → E₂) (θ : H) {S K : Set E₂}
    (hDerivative : ∀ y ∈ S, HasFDerivAt (fun u => F (θ, u))
      (actualWPClosedExteriorChartDerivative F (θ, y)) y)
    (hLocal : ∀ x ∈ K, ∃ U : Set E₂, IsOpen U ∧ x ∈ U ∧ U ⊆ b.target ∩ S ∧
      ∃ e : OpenPartialHomeomorph X ℍ,
        μ.restrict e.source = actualWPHyperbolicDevelopingVolume e ∧
        MapsTo b.symm U e.source ∧
        (∀ y ∈ U, F (θ, y) = ((e (b.symm y)).re, (e (b.symm y)).im))) :
    ((μ.restrict b.source).map b).restrict K = ((volume : Measure E₂).withDensity
      (fun y => ENNReal.ofReal (actualWPClosedDevelopingAreaDensity F (θ, y)))).restrict K := by
  let ν := (μ.restrict b.source).map b
  let m := (volume : Measure E₂).withDensity
    (fun y => ENNReal.ofReal (actualWPClosedDevelopingAreaDensity F (θ, y)))
  have hb : AEMeasurable (b : X → E₂) (μ.restrict b.source) :=
    aemeasurable_restrict_of_measurable_subtype b.open_source.measurableSet
      (continuousOn_iff_continuous_domRestrict.mp b.continuousOn).measurable
  have hPatch {U : Set E₂} (hOpen : IsOpen U) (hSub : U ⊆ b.target ∩ S)
      (e : OpenPartialHomeomorph X ℍ)
      (heArea : μ.restrict e.source = actualWPHyperbolicDevelopingVolume e)
      (he : MapsTo b.symm U e.source)
      (hRead : ∀ y ∈ U, F (θ, y) = ((e (b.symm y)).re, (e (b.symm y)).im)) :
      ν.restrict U = m.restrict U := by
    ext B hB
    let W := B ∩ U
    have hW : MeasurableSet W := hB.inter hOpen.measurableSet
    have hTarget : W ⊆ b.target := fun _ hy => (hSub hy.2).1
    have hImage : b ⁻¹' W ∩ b.source = b.symm '' W := by
      ext x
      constructor
      · rintro ⟨hx, hxs⟩
        exact ⟨b x, hx, b.left_inv hxs⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨show b (b.symm y) ∈ W by rw [b.right_inv (hTarget hy)]; exact hy,
          b.map_target (hTarget hy)⟩
    have hB' : MeasurableSet (b.symm '' W) := originalRealChart_symm_image_measurable b hW hTarget
    have hB'T : b.symm '' W ⊆ e.source := by
      rintro _ ⟨x, hx, rfl⟩
      exact he hx.2
    let E := fun y => e (b.symm y)
    have hInj : InjOn (fun y => F (θ, y)) W := by
      intro x hx y hy hxy
      have hxyE : E x = E y := by
        change F (θ, x) = F (θ, y) at hxy
        rw [hRead x hx.2, hRead y hy.2] at hxy
        exact UpperHalfPlane.ext_re_im (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
      exact b.symm.injOn (hTarget hx) (hTarget hy)
        (e.injOn (he hx.2) (he hy.2) hxyE)
    have hChart := congrArg (fun μ' : Measure X => μ' (b.symm '' W)) heArea
    rw [Measure.restrict_apply hB', inter_eq_left.mpr hB'T,
      actualWPHyperbolicDevelopingVolume_apply e hB',
      inter_eq_left.mpr hB'T, image_image] at hChart
    rw [Measure.restrict_apply hB, Measure.restrict_apply hB]
    change ν W = m W
    dsimp only [ν, m]
    rw [Measure.map_apply_of_aemeasurable hb hW,
      Measure.restrict_apply' b.open_source.measurableSet, hImage, hChart, withDensity_apply _ hW]
    exact actualWPClosedDevelopingChart_volume_eq_lintegral F θ E hW
      (fun y hy => (hDerivative y (hSub hy.2).2).hasFDerivWithinAt) hInj
      (fun y hy => hRead y hy.2)
  choose U hOpen hMem hSub e heArea he hRead using fun x : K => hLocal x.val x.property
  obtain ⟨s, hs, hUnion⟩ := isOpen_iUnion_countable U hOpen
  have hCover : K ⊆ ⋃ i ∈ s, U i := by
    rw [hUnion]
    exact fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hMem ⟨x, hx⟩⟩
  have hSame : ν.restrict (⋃ i ∈ s, U i) = m.restrict (⋃ i ∈ s, U i) :=
    (Measure.restrict_biUnion_congr hs).mpr fun i _ =>
      hPatch (hOpen i) (hSub i) (e i) (heArea i) (he i) (hRead i)
  simpa only [Measure.restrict_restrict_of_subset hCover] using
    congrArg (fun μ' : Measure E₂ => μ'.restrict K) hSame

end WP.V5.GenuineChildCut
