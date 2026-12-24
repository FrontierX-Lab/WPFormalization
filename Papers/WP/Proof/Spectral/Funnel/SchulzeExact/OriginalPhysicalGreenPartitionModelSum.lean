import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalPhysicalRelativeRegularTrace

/-! The actual positive and cofinite physical partitions supply the
matched analytic model correction, with one marked and two ordinary ends. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.AxisClassification
open Axial.CyclicCoordinates
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open scoped BigOperators NNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.SchulzeExact

local instance (a : ℝ≥0) : DiscreteTopology (sourceGroup a) :=
  literalNormalSourceFamily.discrete a
local instance (a : ℝ≥0) : IsCancelSMul (sourceGroup a) ℍ := literalNormalSourceFamily.free a

private theorem original_physical_ordinary_green_height_data (e m : ℝ)
    (he : 0 < e) (hem : e < m) : 0 < uniformHeight e ∧ uniformHeight m < uniformHeight e := by
  unfold uniformHeight
  have he' := mul_pos (by norm_num : (0 : ℝ) < 2) (Real.sinh_pos_iff.mpr he)
  exact ⟨one_div_pos.mpr he',one_div_lt_one_div_of_lt he'
    (mul_lt_mul_of_pos_left (Real.sinh_lt_sinh.mpr hem) (by norm_num))⟩

private theorem original_physical_ordinary_green_tail {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (j : ParabolicCuspClass Γ) (g : primitiveParabolics Γ)
    (hForm : inFrame (classUnitFrame Γ j) g.val = unipotent 1 ∨
      inFrame (classUnitFrame Γ j) g.val = -unipotent 1)
    (hRegion : displacementRegion g.val (1 / 4) =
      displacementRegion (cuspClassPrimitive Γ j).val (1 / 4))
    (e m : ℝ) (he : 0 < e) (hem : e < m) (hm : m < 1 / 4)
    (χQ : OrbitSurface Γ → ℝ)
    (hχ : ∀ x ∈ displacementRegion (cuspClassPrimitive Γ j).val (1 / 4),
      χQ (OrbitSurface.projection Γ x) = physicalEndExteriorCutoff (uniformHeight m)
        (uniformHeight e) ((classUnitFrame Γ j)⁻¹ • x).im)
    (r w : ℝ) (hr : 1 < r) (hw : 1 < w) :
    let U := displacementRegion g.val (1 / 4)
    let D := (fun x : ℍ => classUnitFrame Γ j • x) '' {x : ℍ | x.re ∈ Ico 0 1}
    let W := unitCuspGreenComplementWeight (uniformHeight m) (uniformHeight e)
    let A := (uniformHeight e)⁻¹
    (∫ x in D, (1 - actualGreenEndCutoffLift U χQ x ^ 2) *
      originalInitialCyclicModelRow g.val r w x) =
      (physicalCyclicGreenTail 0 A W (r : ℂ) - physicalCyclicGreenTail 0 A W (w : ℂ)).re := by
  intro U D W A
  obtain ⟨heH,hemH⟩ := original_physical_ordinary_green_height_data e m he hem
  obtain ⟨hCC,hB,hOff,_⟩ := unit_cusp_green_complement_weight
    (uniformHeight m) (uniformHeight e) heH hemH
  have hL := original_ordinary_cusp_soft_complement_weight j g hRegion e m he hem hm χQ hχ
  exact (original_unit_cusp_green_complement_tail_readout (classUnitFrame Γ j) g.val g.property
    hForm A (inv_pos.mpr heH) W hCC.measurable hB hOff
    (actualGreenEndCutoffLift U χQ) hL r w hr hw).2

set_option maxHeartbeats 1400000 in
-- The hyperbolic fundamental domain and the ordinary strips use their own exact measures.
/-- The same geometric positive squared partition supplies both its
literal initial trace and the sum of actual complete model corrections. -/
theorem original_positive_physical_green_partition_model_sum
    (F : NormalSourceFamily) (a : ℝ≥0) (ha : a ≠ 0)
    [Fintype (ParabolicCuspClass (sourceGroup a))]
    (hCard : Fintype.card (ParabolicCuspClass (sourceGroup a)) = 2)
    (r w : ℝ) (hr : 1 < r) (hw : 1 < w)
    (γ : sourceGroup a) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hPrim : ∀ g : sourceGroup a, ∀ k : ℕ, 2 ≤ k → g^k ≠ γ)
    (hLen : translationLength (γ : SL(2, ℝ)) = (a : ℝ))
    (V : Set ℍ) (hV : IsOpen V)
    (hSat : ∀ h : Subgroup.zpowers γ, ∀ x, h • x ∈ V ↔ x ∈ V)
    (hFibre : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection (sourceGroup a) x =
      OrbitSurface.projection (sourceGroup a) y → ∃ h : Subgroup.zpowers γ, h • x = y)
    (e m : ℝ) (he : 0 < e) (hem : e < m) (hm : m < 1 / 4)
    (θ : OrbitSurface (sourceGroup a) → ℝ)
    (χQ : Option (ParabolicCuspClass (sourceGroup a)) → OrbitSurface (sourceGroup a) → ℝ)
    (hθ : Continuous θ) (hθK : HasCompactSupport θ) (hχ : ∀ j, Continuous (χQ j))
    (hSupp : ∀ j, tsupport (χQ j) ⊆ j.elim (OrbitSurface.projection (sourceGroup a) '' V)
      (cuspClassRegionAt (sourceGroup a) (1 / 4)))
    (hOne : ∀ j q, q ∈ cuspClassRegionAt (sourceGroup a) e j → χQ (some j) q = 1)
    (hSq : ∀ q, θ q ^ 2 + ∑ j, χQ j q ^ 2 = 1)
    (k : ℝ) (hk : |k| = translationLength (γ : SL(2, ℝ)))
    (left right : ℝ) (hOrder : left < right) (hRight : right < 0)
    (hMark : ∀ x ∈ V, χQ none (OrbitSurface.projection (sourceGroup a) x) =
      physicalEndExteriorCutoff left right (k * (coordinates γ hγ x).1))
    (hMarkOff : ∀ x ∉ V, k * (coordinates γ hγ x).1 ≤ left)
    (hOrd : ∀ j x, x ∈ displacementRegion (cuspClassPrimitive (sourceGroup a) j).val (1 / 4) →
      χQ (some j) (OrbitSurface.projection (sourceGroup a) x) =
        physicalEndExteriorCutoff (uniformHeight m) (uniformHeight e)
          ((classUnitFrame (sourceGroup a) j)⁻¹ • x).im)
    (g : ParabolicCuspClass (sourceGroup a) → primitiveParabolics (sourceGroup a))
    (hLabel : ∀ j, Quotient.mk (parabolicCuspSetoid (sourceGroup a)) (g j) = j)
    (hForm : ∀ j, inFrame (classUnitFrame (sourceGroup a) j) (g j).val = unipotent 1 ∨
      inFrame (classUnitFrame (sourceGroup a) j) (g j).val = -unipotent 1)
    (hRegion : ∀ j ε, displacementRegion (g j).val ε =
      displacementRegion (cuspClassPrimitive (sourceGroup a) j).val ε) :
    let Γ := sourceGroup a
    let gen (j : Option (ParabolicCuspClass Γ)) : Γ := j.elim γ (fun i => (g i).val)
    let U (j : Option (ParabolicCuspClass Γ)) :=
      j.elim V (fun i => displacementRegion (g i).val (1 / 4))
    let χ (j : Option (ParabolicCuspClass Γ)) := actualGreenEndCutoffLift (U j) (χQ j)
    let L := Subgroup.zpowers (γ : SL(2, ℝ))
    let hL : L ≤ Γ := Subgroup.zpowers_le.mpr γ.property
    let _ : DiscreteTopology L := SubgroupLoops.discrete_of_le L Γ hL
    let _ : IsCancelSMul L ℍ := SubgroupLoops.free_of_le L Γ hL
    let D (j : Option (ParabolicCuspClass Γ)) := j.elim (OrbitSurface.fundamentalDomain L)
      (fun i => (fun x : ℍ => classUnitFrame Γ i • x) '' {x : ℍ | x.re ∈ Ico 0 1})
    let c := freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ)
    let P := originalInitialGreenDifferenceProfile r w c
    let B := (uniformHeight e)⁻¹
    let W := signedAreaGreenComplementWeight left right
    let Z := unitCuspGreenComplementWeight (uniformHeight m) (uniformHeight e)
    let E (j : Option (ParabolicCuspClass Γ)) := ∫ x in D j,
      (1 - χ j x ^ 2) * originalInitialCyclicModelRow (gen j) r w x
    OriginalPhysicalGreenInitialTraceReadout F a r w c θ
      (fun j => originalLocalizedCyclicGreenDiagonal (gen j) P (χ j)) E ∧
    (∑ j, E j) = (physicalTotalCyclicGreenTail a (-right) B W Z (r : ℂ) -
      physicalTotalCyclicGreenTail a (-right) B W Z (w : ℂ)).re := by
  intro Γ gen U χ L hL hDisc hFree D c P B W Z E
  have hC := continuousOn_original_initial_green_abel_profile r w hr hw
  refine ⟨original_positive_physical_green_initial_trace_fixed_cusps F a ha r w hr hw c hC
    γ hγ hPrim hLen V hV hSat hFibre e he (hem.le.trans hm.le) θ χQ hθ hθK hχ hSupp hOne hSq
    g hLabel hForm hRegion,?_⟩
  apply physical_positive_model_complement_sum hCard a (-right) B W Z (r : ℂ) (w : ℂ) E
  · obtain ⟨hCM,hBM,hOff⟩ := signed_area_green_complement_weight left right hOrder
    have hL : ∀ x, W ((-k) * (coordinates γ hγ x).1) = 1 - χ none x ^ 2 := by
      intro x
      apply physical_signed_area_green_lift_weight V (χQ none)
        (fun x => (-k) * (coordinates γ hγ x).1) left right hOrder
      · intro y hy
        simpa only [neg_mul,neg_neg] using hMark y hy
      · intro y hy
        simpa only [neg_mul,neg_neg] using hMarkOff y hy
    have hVal := (original_marked_waist_green_complement_tail_readout γ hγ hPrim (-k)
      (by simpa only [abs_neg] using hk) (-right) (neg_pos.mpr hRight) W hCM.measurable hBM
      hOff (χ none) hL r w hr hw).2
    have hLen' : (⟨translationLength (γ : SL(2, ℝ)),
      (translationLength_pos (γ : SL(2, ℝ)) hγ).le⟩ : ℝ≥0) = a := Subtype.ext hLen
    simpa only [E,D,gen,Option.elim_none,hLen'] using hVal
  · intro j
    exact original_physical_ordinary_green_tail j (g j) (hForm j) (hRegion j (1 / 4))
      e m he hem hm (χQ (some j)) (hOrd j) r w hr hw

set_option maxHeartbeats 1300000 in
-- The finite endpoint is the literal original three-cusp quotient.
/-- At zero waist the marked primitive cusp and the two ordinary
primitive cusps give exactly the same measured analytic model correction. -/
theorem original_zero_physical_green_partition_model_sum
    (F : NormalSourceFamily) [Fintype (ParabolicCuspClass (sourceGroup 0))]
    (hCard : Fintype.card (ParabolicCuspClass (sourceGroup 0)) = 3)
    (r w : ℝ) (hr : 1 < r) (hw : 1 < w)
    (j₀ : ParabolicCuspClass (sourceGroup 0)) (e m ε : ℝ)
    (he : 0 < e) (hem : e < m) (hm : m < 1 / 4) (hε : 0 < ε) (hεQ : ε ≤ 1 / 4)
    (θ : OrbitSurface (sourceGroup 0) → ℝ)
    (χQ : ParabolicCuspClass (sourceGroup 0) → OrbitSurface (sourceGroup 0) → ℝ)
    (hθ : Continuous θ) (hθK : HasCompactSupport θ) (hχ : ∀ j, Continuous (χQ j))
    (hSupp : ∀ j, tsupport (χQ j) ⊆ cuspClassRegionAt (sourceGroup 0) (1 / 4) j)
    (hOne : ∀ j q, q ∈ cuspClassRegionAt (sourceGroup 0) ε j → χQ j q = 1)
    (hSq : ∀ q, θ q ^ 2 + ∑ j, χQ j q ^ 2 = 1)
    (hMark : ∀ x ∈ displacementRegion (cuspClassPrimitive (sourceGroup 0) j₀).val (1 / 4),
      χQ j₀ (OrbitSurface.projection (sourceGroup 0) x) =
        physicalEndExteriorCutoff (-(1 / 32)) (-(1 / 64))
          (-1 / ((classUnitFrame (sourceGroup 0) j₀)⁻¹ • x).im))
    (hOrd : ∀ j ≠ j₀, ∀ x ∈
      displacementRegion (cuspClassPrimitive (sourceGroup 0) j).val (1 / 4),
      χQ j (OrbitSurface.projection (sourceGroup 0) x) =
        physicalEndExteriorCutoff (uniformHeight m) (uniformHeight e)
          ((classUnitFrame (sourceGroup 0) j)⁻¹ • x).im)
    (g : ParabolicCuspClass (sourceGroup 0) → primitiveParabolics (sourceGroup 0))
    (hLabel : ∀ j, Quotient.mk (parabolicCuspSetoid (sourceGroup 0)) (g j) = j)
    (hForm : ∀ j, inFrame (classUnitFrame (sourceGroup 0) j) (g j).val = unipotent 1 ∨
      inFrame (classUnitFrame (sourceGroup 0) j) (g j).val = -unipotent 1)
    (hRegion : ∀ j ε, displacementRegion (g j).val ε =
      displacementRegion (cuspClassPrimitive (sourceGroup 0) j).val ε) :
    let Γ := sourceGroup 0
    let U (j : ParabolicCuspClass Γ) := displacementRegion (g j).val (1 / 4)
    let χ (j : ParabolicCuspClass Γ) := actualGreenEndCutoffLift (U j) (χQ j)
    let D (j : ParabolicCuspClass Γ) :=
      (fun x : ℍ => classUnitFrame Γ j • x) '' {x : ℍ | x.re ∈ Ico 0 1}
    let c := freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ)
    let P := originalInitialGreenDifferenceProfile r w c
    let B := (uniformHeight e)⁻¹
    let W := signedAreaGreenComplementWeight (-(1 / 32)) (-(1 / 64))
    let Z := unitCuspGreenComplementWeight (uniformHeight m) (uniformHeight e)
    let E (j : ParabolicCuspClass Γ) := ∫ x in D j,
      (1 - χ j x ^ 2) * originalInitialCyclicModelRow (g j).val r w x
    OriginalPhysicalGreenInitialTraceReadout F 0 r w c θ
      (fun j => originalLocalizedCyclicGreenDiagonal (g j).val P (χ j)) E ∧
    (∑ j, E j) = (physicalTotalCyclicGreenTail 0 (1 / 64) B W Z (r : ℂ) -
      physicalTotalCyclicGreenTail 0 (1 / 64) B W Z (w : ℂ)).re := by
  intro Γ U χ D c P B W Z E
  have hC := continuousOn_original_initial_green_abel_profile r w hr hw
  refine ⟨original_zero_physical_green_initial_trace_fixed_cusps F r w hr hw c hC
    ε hε hεQ θ χQ hθ hθK hχ hSupp hOne hSq g hLabel hForm hRegion,?_⟩
  apply physical_zero_model_complement_sum hCard j₀ (1 / 64) B W Z (r : ℂ) (w : ℂ) E
  · have hOrder : -(1 / 32 : ℝ) < -(1 / 64 : ℝ) := by norm_num
    obtain ⟨hCM,hBM,hOff⟩ := signed_area_green_complement_weight (-(1 / 32)) (-(1 / 64)) hOrder
    have hL := original_marked_cusp_soft_complement_weight j₀ (g j₀) (hRegion j₀ (1 / 4))
      (χQ j₀) hMark
    exact (original_unit_cusp_green_complement_tail_readout (classUnitFrame Γ j₀) (g j₀).val
      (g j₀).property (hForm j₀) (1 / 64) (by norm_num) W hCM.measurable hBM
      (by simpa only [neg_neg] using hOff) (χ j₀) hL r w hr hw).2
  · intro j hj
    exact original_physical_ordinary_green_tail j (g j) (hForm j) (hRegion j (1 / 4))
      e m he hem hm (χQ j) (hOrd j hj) r w hr hw

end WP.V5.Spectral.SchulzeExact
