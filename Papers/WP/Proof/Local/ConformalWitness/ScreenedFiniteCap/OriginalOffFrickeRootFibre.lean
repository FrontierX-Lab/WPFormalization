import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalStarOffScreen
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.RootFibreArea
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalPlanarCapFibres

/-! The area-root factor for the original cap complement. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Metric MeasureTheory
open scoped Classical BigOperators ENNReal UpperHalfPlane MatrixGroups
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Statements
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.BadCapMultiplicity
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Local.ConformalWitness.Neighborhoods
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.GenuineChildCut
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Local.ParabolicMean WP.V5.RawFibre

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  (hc : CompleteAmbient A) {SB : SourceBundle A hc}
  {g n : ℕ} (hs : WP.Stable g n)

local notation "Γ₀" X => SB.group g n hs X
local notation "B₀" X => A.model g n X
local notation "l₀" X => chosenSourceLift (BorderedGeometry.surface (B₀ X))
local instance (X : G.Moduli g n (fun _ => 0)) : DiscreteTopology (l₀ X).group :=
  source_lift_discrete (B₀ X).surface (l₀ X)
local instance (X : G.Moduli g n (fun _ => 0)) : IsCancelSMul (l₀ X).group ℍ :=
  source_lift_free (B₀ X).surface (l₀ X)

variable (L₀ R₁ : ℝ)

/-- The actual root fibre is the closed distance tube of the original
simple waist in the original surface. -/
def originalOneWaistTube (X : G.Moduli g n (fun _ => 0))
    (ω : Window (B₀ X) 1 L₀) : Set (OrbitSurface (Γ₀ X)) := by
  letI := nativeMetric (Γ₀ X)
  exact {q | infDist q (nativeLiftIsometry (Γ₀ X) (l₀ X) ''
    Classes.trace (l₀ X).group (nativeTuple (B₀ X) (hc g n X) (l₀ X) ω 0)) ≤ R₁}

theorem measurableSet_originalOneWaistTube (X : G.Moduli g n (fun _ => 0))
    (ω : Window (B₀ X) 1 L₀) : MeasurableSet (originalOneWaistTube hc (SB:=SB) hs L₀ R₁ X ω) := by
  let := nativeMetric (Γ₀ X)
  exact (isClosed_le (continuous_infDist_pt _) continuous_const).measurableSet

theorem originalOneWaistTube_area_le (hR₁ : 0 ≤ R₁) (X : G.Moduli g n (fun _ => 0))
    (ω : Window (B₀ X) 1 L₀) :
    area (Γ₀ X) (originalOneWaistTube hc (SB:=SB) hs L₀ R₁ X ω) ≤
      ENNReal.ofReal (2*L₀*Real.sinh R₁) := by
  have h := original_root_fibre_waist_area_le (Γ₀ X) (l₀ X)
    (nativeTuple (B₀ X) (hc g n X) (l₀ X) ω 0) R₁
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (Real.sinh_nonneg_iff.mpr hR₁)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [nativeTuple,primitiveEquiv_length]
  exact ω.property.2.2.2 0

variable (W : ClassicalWPSource SB) (S : ClassicalBorderedSlices W)
  (D : MulticurveCutData n 1) (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))
  {Q : CofiniteSurfaceGroup} {k : ℕ} (R : PeripheralSystem Q.val k)
  {Z : Set (Fin k)} (σ : Set (TotalModuli R Z)) (c : Fin D.components)

local notation "β" => sourceCuspEquiv W g n hs
local notation "test" => cutOffIntrinsicFrickeScreen R σ W S D st c

/-- Area rooting of the original masked count on a specified physical fibre. -/
private def originalOffFrickeRootFibreSum
    (F : ∀ p : ActualPoint A hc β D L₀,
      PieceTuple (G:=G) D (actualLengths A hc β D L₀ p).val)
    (X : G.Moduli g n (fun _ => 0))
    (U : Window (B₀ X) 1 L₀ → Set (OrbitSurface (Γ₀ X)))
    (q : OrbitSurface (Γ₀ X)) : ℝ≥0∞ :=
  ∑' ω : Window (B₀ X) 1 L₀,
    if h : Nonempty (MulticurveCutData.Isomorphism
        (descriptor (B₀ X) (hc g n X) (l₀ X) (β X) ω) D) then
      test (decode A hc β D L₀ W S st F ⟨X,ω,h⟩) *
        (U ω).indicator (fun _ => (1 : ℝ≥0∞)) q
    else 0

private theorem measurable_originalOffFrickeRootFibreSum
    (F : ∀ p : ActualPoint A hc β D L₀,
      PieceTuple (G:=G) D (actualLengths A hc β D L₀ p).val)
    (X : G.Moduli g n (fun _ => 0))
    (U : Window (B₀ X) 1 L₀ → Set (OrbitSurface (Γ₀ X)))
    (hU : ∀ ω, MeasurableSet (U ω)) :
    Measurable (originalOffFrickeRootFibreSum hc hs L₀ W S D st R σ c F X U) := by
  classical
  unfold originalOffFrickeRootFibreSum
  apply Measurable.tsum
  intro ω
  by_cases h : Nonempty (MulticurveCutData.Isomorphism
      (descriptor (B₀ X) (hc g n X) (l₀ X) (β X) ω) D)
  · simp only [dite_eq_left h]
    exact measurable_const.mul (measurable_const.indicator
      (hU ω))
  · simp only [dite_eq_right h]
    exact measurable_const

/-- The integral is bounded by the fibre area times the same original cut count. -/
private theorem originalOffFrickeRootFibreSum_area_le
    (F : ∀ p : ActualPoint A hc β D L₀,
      PieceTuple (G:=G) D (actualLengths A hc β D L₀ p).val)
    (X : G.Moduli g n (fun _ => 0)) (C : ℝ≥0∞)
    (U : Window (B₀ X) 1 L₀ → Set (OrbitSurface (Γ₀ X)))
    (hU : ∀ ω, MeasurableSet (U ω)) (hArea : ∀ ω, area (Γ₀ X) (U ω) ≤ C) :
    (∫⁻ q, originalOffFrickeRootFibreSum hc hs L₀ W S D st R σ c F X U q ∂area (Γ₀ X)) ≤
      C * trueShapeSum A hc β D L₀ W S st F test X := by
  unfold originalOffFrickeRootFibreSum trueShapeSum
  rw [lintegral_tsum,←ENNReal.tsum_mul_left]
  · apply ENNReal.tsum_le_tsum
    intro ω
    by_cases h : Nonempty (MulticurveCutData.Isomorphism
        (descriptor (B₀ X) (hc g n X) (l₀ X) (β X) ω) D)
    · let B := U ω
      have hB := hU ω
      have hI : Measurable (B.indicator (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hB
      simp only [dite_eq_left h]
      rw [lintegral_const_mul _ hI,lintegral_indicator_fun_one hB,mul_comm]
      exact mul_le_mul_of_nonneg_right (hArea ω) zero_le
    · simp only [dite_eq_right h,lintegral_zero,mul_zero,le_refl]
  · intro ω
    by_cases h : Nonempty (MulticurveCutData.Isomorphism
        (descriptor (B₀ X) (hc g n X) (l₀ X) (β X) ω) D)
    · simp only [dite_eq_left h]
      exact (Measurable.mul measurable_const (measurable_const.indicator
        (hU ω))).aemeasurable
    · simp only [dite_eq_right h]
      exact aemeasurable_const

/-- Root by true original area within the physical tube of each off-screen
cap. Each term has the same direct original cut observable. -/
def originalOffFrickeNearRootSum
    (F : ∀ p : ActualPoint A hc β D L₀,
      PieceTuple (G:=G) D (actualLengths A hc β D L₀ p).val)
    (X : G.Moduli g n (fun _ => 0)) (q : OrbitSurface (Γ₀ X)) : ℝ≥0∞ :=
  originalOffFrickeRootFibreSum hc hs L₀ W S D st R σ c F X
    (originalOneWaistTube hc (SB:=SB) hs L₀ R₁ X) q

theorem measurable_originalOffFrickeNearRootSum
    (F : ∀ p : ActualPoint A hc β D L₀,
      PieceTuple (G:=G) D (actualLengths A hc β D L₀ p).val)
    (X : G.Moduli g n (fun _ => 0)) :
    Measurable (originalOffFrickeNearRootSum hc hs L₀ R₁ W S D st R σ c F X) :=
  measurable_originalOffFrickeRootFibreSum hc hs L₀ W S D st R σ c F X _
    (measurableSet_originalOneWaistTube hc (SB:=SB) hs L₀ R₁ X)

/-- Per original surface, the relative root mass is bounded by the
printed ambient tube area times the same unrooted cut incidence. -/
theorem originalOffFrickeNearRootSum_area_le
    (F : ∀ p : ActualPoint A hc β D L₀,
      PieceTuple (G:=G) D (actualLengths A hc β D L₀ p).val)
    (hR₁ : 0 ≤ R₁) (X : G.Moduli g n (fun _ => 0)) :
    (∫⁻ q, originalOffFrickeNearRootSum hc hs L₀ R₁ W S D st R σ c F X q ∂area (Γ₀ X)) ≤
      ENNReal.ofReal (2*L₀*Real.sinh R₁) *
        trueShapeSum A hc β D L₀ W S st F test X :=
  originalOffFrickeRootFibreSum_area_le hc hs L₀ W S D st R σ c F X _ _
    (measurableSet_originalOneWaistTube hc (SB:=SB) hs L₀ R₁ X)
    (originalOneWaistTube_area_le hc (SB:=SB) hs L₀ R₁ hR₁ X)

private theorem originalOffFrickeRootFibreSum_areaRoot_le
    (F : ∀ p : ActualPoint A hc β D L₀,
      PieceTuple (G:=G) D (actualLengths A hc β D L₀ p).val)
    (X : G.Moduli g n (fun _ => 0)) (C : ℝ≥0∞)
    (U : Window (B₀ X) 1 L₀ → Set (OrbitSurface (Γ₀ X)))
    (hU : ∀ ω, MeasurableSet (U ω)) (hArea : ∀ ω, area (Γ₀ X) (U ω) ≤ C) :
    (∫⁻ q, originalOffFrickeRootFibreSum hc hs L₀ W S D st R σ c F X U q
      ∂WP.V5.Local.Representation.areaRootLaw (Γ₀ X)) ≤
       C * ((ENNReal.ofReal (physicalArea g n))⁻¹ * trueShapeSum A hc β D L₀ W S st F test X) := by
  have hA : area (Γ₀ X) univ = ENNReal.ofReal (physicalArea g n) := SB.actualArea g n hs X
  rw [WP.V5.Local.Representation.areaRootLaw,lintegral_smul_measure,smul_eq_mul,hA]
  refine (mul_le_mul_of_nonneg_left
    (originalOffFrickeRootFibreSum_area_le hc hs L₀ W S D st R σ c F X C U hU hArea)
    zero_le).trans_eq ?_
  ac_rfl

/-- Exactly the original normalized area root on the same surface. -/
theorem originalOffFrickeNearRootSum_areaRoot_le
    (F : ∀ p : ActualPoint A hc β D L₀,
      PieceTuple (G:=G) D (actualLengths A hc β D L₀ p).val)
    (hR₁ : 0 ≤ R₁) (X : G.Moduli g n (fun _ => 0)) :
    (∫⁻ q, originalOffFrickeNearRootSum hc hs L₀ R₁ W S D st R σ c F X q
      ∂WP.V5.Local.Representation.areaRootLaw (Γ₀ X)) ≤
      ENNReal.ofReal (2*L₀*Real.sinh R₁) *
       ((ENNReal.ofReal (physicalArea g n))⁻¹ * trueShapeSum A hc β D L₀ W S st F test X) :=
  originalOffFrickeRootFibreSum_areaRoot_le hc hs L₀ W S D st R σ c F X _ _
    (measurableSet_originalOneWaistTube hc (SB:=SB) hs L₀ R₁ X)
    (originalOneWaistTube_area_le hc (SB:=SB) hs L₀ R₁ hR₁ X)

/-- The open interior of the actual finite area cap of the stated cusp
type, on the original quotient used by the WP source. -/
def originalOneWaistInside (j : ℕ) (X : G.Moduli g n (fun _ => 0))
    (ω : Window (B₀ X) 1 L₀) : Set (OrbitSurface (Γ₀ X)) :=
  if h : planarClass (j+2) (descriptor (B₀ X) (hc g n X) (l₀ X) (β X) ω) then
    originalPlanarCapFibre A hc W hs X j L₀ ⟨ω,h⟩ else ∅

theorem measurableSet_originalOneWaistInside (j : ℕ) (X : G.Moduli g n (fun _ => 0))
    (ω : Window (B₀ X) 1 L₀) :
    MeasurableSet (originalOneWaistInside hc hs L₀ W j X ω) := by
  unfold originalOneWaistInside
  split_ifs with h
  · exact (isOpen_originalPlanarCapFibre A hc W hs X j L₀ ⟨ω,h⟩).measurableSet
  · exact MeasurableSet.empty

theorem originalOneWaistInside_area_le (C : QuotientClassicalGeometry) (j : ℕ)
    (X : G.Moduli g n (fun _ => 0)) (ω : Window (B₀ X) 1 L₀)
    (hA : 2 * ENNReal.ofReal (localFiniteCapArea j) < ENNReal.ofReal (physicalArea g n)) :
    area (Γ₀ X) (originalOneWaistInside hc hs L₀ W j X ω) ≤
      ENNReal.ofReal (localFiniteCapArea j) := by
  unfold originalOneWaistInside
  split_ifs with h
  · apply originalPlanarCapFibre_area_le A hc W hs X C j L₀ ⟨ω,h⟩
    rw [show area (Γ₀ X) univ = ENNReal.ofReal (physicalArea g n) from SB.actualArea g n hs X]
    exact hA
  · simp

/-- Actual marked root-in-cap contribution for the original finite planar cap. -/
def originalOffFrickeInsideRootSum
    (F : ∀ p : ActualPoint A hc β D L₀,
      PieceTuple (G:=G) D (actualLengths A hc β D L₀ p).val)
    (j : ℕ) (X : G.Moduli g n (fun _ => 0)) (q : OrbitSurface (Γ₀ X)) : ℝ≥0∞ :=
  originalOffFrickeRootFibreSum hc hs L₀ W S D st R σ c F X
    (originalOneWaistInside hc hs L₀ W j X) q

theorem measurable_originalOffFrickeInsideRootSum
    (F : ∀ p : ActualPoint A hc β D L₀,
      PieceTuple (G:=G) D (actualLengths A hc β D L₀ p).val)
    (j : ℕ) (X : G.Moduli g n (fun _ => 0)) :
    Measurable (originalOffFrickeInsideRootSum hc hs L₀ W S D st R σ c F j X) :=
  measurable_originalOffFrickeRootFibreSum hc hs L₀ W S D st R σ c F X _
    (measurableSet_originalOneWaistInside hc hs L₀ W j X)

/-- The printed finite cap area is the root intensity factor for the
actual interiors. Rooting and the cut deck are those of the same source. -/
theorem originalOffFrickeInsideRootSum_areaRoot_le
    (F : ∀ p : ActualPoint A hc β D L₀,
      PieceTuple (G:=G) D (actualLengths A hc β D L₀ p).val)
    (C : QuotientClassicalGeometry) (j : ℕ) (X : G.Moduli g n (fun _ => 0))
    (hA : 2 * ENNReal.ofReal (localFiniteCapArea j) < ENNReal.ofReal (physicalArea g n)) :
    (∫⁻ q, originalOffFrickeInsideRootSum hc hs L₀ W S D st R σ c F j X q
      ∂WP.V5.Local.Representation.areaRootLaw (Γ₀ X)) ≤
      ENNReal.ofReal (localFiniteCapArea j) *
       ((ENNReal.ofReal (physicalArea g n))⁻¹ * trueShapeSum A hc β D L₀ W S st F test X) :=
  originalOffFrickeRootFibreSum_areaRoot_le hc hs L₀ W S D st R σ c F X _ _
    (measurableSet_originalOneWaistInside hc hs L₀ W j X)
    (fun ω => originalOneWaistInside_area_le hc hs L₀ W C j X ω hA)

section PlanarStars

open WP.RandomGeometry WP.V5.Local.WPSource WP.V5.Stage1.PositivePlanar
open WP.V5.Local.ConformalWitness.FiniteCuspCap WP.V5.Local.ConformalWitness.BadCapMultiplicity
open WP.V5.OuterAssembly WP.V5.CutEdgeReindex

variable (bW : ClassicalWPSource SB) (bS : ClassicalBorderedSlices bW) (hk : 2 ≤ k)
  (hCapStable : WP.Stable 0 (k+1))
  (K : JointBorderedTypeSource (bS.typeSource 0 (k+1) hCapStable) (oneWaistFace k))
  (σK : Set (TotalModuli (bW.typeData 0 (k+1) hCapStable).referencePeripheral (oneWaistFace k)))

local notation "β₁" => sourceCuspEquiv bW g n hs
local notation "R₀" => ClassicalWPTypeSource.referencePeripheral (bW.typeData 0 (k+1) hCapStable)
local notation "D[" f "]" => generalPlanarStarCut g n 1 (fun _ => k) f
local notation "stD[" f ", " p "]" => generalPlanarStarCut_stable g n 1 (fun _ => k) f p (fun _ => hk)
local notation "cap" => Fin.succ (0 : Fin 1)

/-- The compact-screen error in the original one-waist marked rooted
fibre has the physical factor 2 L₀ sinh R₁ times the actual normalized
one-waist cap-complement intensity. -/
theorem actual_wp_offFricke_near_root_mean_le
    (hg₃ : 3 ≤ g) (hvol : 0 < volumeModel P g n) (hR₁ : 0 ≤ R₁)
    (hσK : MeasurableSet σK) {m : ℕ}
    (b : Fin m → Deck (bW.typeData 0 (k+1) hCapStable).reference.val)
    (hb : Subgroup.closure (range b) = ⊤) :
    let hg : 2 ≤ g := by omega
    ∃ F : ∀ (f : PlanarLabelBlocks n 1 (fun _ => k)) (p : ActualPoint A hc β₁ D[f] L₀),
      PieceTuple (G:=G) D[f] (actualLengths A hc β₁ D[f] L₀ p).val,
      (∀ (f : PlanarLabelBlocks n 1 (fun _ => k)) (p : ActualPoint A hc β₁ D[f] L₀),
        ∃ a : MulticurveCutData.Isomorphism (actualDescriptor A hc β₁ D[f] L₀ p) D[f],
          cutOffIntrinsicFrickeScreen R₀ σK bW bS D[f] stD[f, hg] cap
            (decode A hc β₁ D[f] L₀ bW bS stD[f, hg] (F f) p) =
            physicalOffIntrinsicFrickeScreen R₀ σK
              (actualPiece A hc β₁ D[f] L₀ p (a.vertexEquiv.symm cap)).model.surface) ∧
      (∫⁻ X, ∫⁻ q, (∑ f : PlanarLabelBlocks n 1 (fun _ => k),
          originalOffFrickeNearRootSum hc hs L₀ R₁ bW bS D[f] stD[f, hg] R₀ σK cap (F f) X q)
          ∂WP.V5.Local.Representation.areaRootLaw (Γ₀ X) ∂wpProbability G g n) ≤
        ENNReal.ofReal (2*L₀*Real.sinh R₁) *
        ∫⁻ x, ENNReal.ofReal (prelimitCapWaistDensity P g n k (x.val 0)) *
          ((K.kernel (oneWaistLengthFace k x) univ)⁻¹ * K.kernel (oneWaistLengthFace k x) σKᶜ)
            ∂orderedLengthMeasure 1 L₀ := by
  let hg : 2 ≤ g := by omega
  obtain ⟨F,hPhysical,_hMeas,hBound⟩ := actual_fixed_type_offFricke_star_mean_per_area_le
    hg hk hc bW bS hs L₀ hCapStable K σK hg₃ hvol hσK b hb
  refine ⟨F,hPhysical,?_⟩
  let a := (ENNReal.ofReal (physicalArea g n))⁻¹
  let U : ℝ≥0∞ := ENNReal.ofReal (2*L₀*Real.sinh R₁)
  have ha : a ≠ ⊤ := ENNReal.inv_ne_top.mpr
    (ENNReal.ofReal_ne_zero_iff.mpr (physicalArea_pos g n hs))
  change _ ≤ U * _
  apply le_trans ?_ (mul_le_mul_of_nonneg_left hBound zero_le)
  rw [←lintegral_const_mul' a _ ha,←lintegral_const_mul' U _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro X
  dsimp only
  rw [lintegral_finsetSum _ (fun f _ => measurable_originalOffFrickeNearRootSum
    hc hs L₀ R₁ bW bS D[f] stD[f, hg] R₀ σK cap (F f) X),
    Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun f _ =>
    originalOffFrickeNearRootSum_areaRoot_le hc hs L₀ R₁ bW bS D[f] stD[f, hg] R₀ σK cap
      (F f) hR₁ X)

/-- The original area-rooted cap interiors use the exact cap area times
the same normalized compact Fricke tail. -/
theorem actual_wp_offFricke_inside_root_mean_le
    (hg₃ : 3 ≤ g) (hvol : 0 < volumeModel P g n) (C : QuotientClassicalGeometry)
    (hA : 2 * ENNReal.ofReal (localFiniteCapArea (k-2)) < ENNReal.ofReal (physicalArea g n))
    (hσK : MeasurableSet σK) {m : ℕ}
    (b : Fin m → Deck (bW.typeData 0 (k+1) hCapStable).reference.val)
    (hb : Subgroup.closure (range b) = ⊤) :
    let hg : 2 ≤ g := by omega
    ∃ F : ∀ (f : PlanarLabelBlocks n 1 (fun _ => k)) (p : ActualPoint A hc β₁ D[f] L₀),
      PieceTuple (G:=G) D[f] (actualLengths A hc β₁ D[f] L₀ p).val,
      (∀ (f : PlanarLabelBlocks n 1 (fun _ => k)) (p : ActualPoint A hc β₁ D[f] L₀),
        ∃ a : MulticurveCutData.Isomorphism (actualDescriptor A hc β₁ D[f] L₀ p) D[f],
          cutOffIntrinsicFrickeScreen R₀ σK bW bS D[f] stD[f, hg] cap
            (decode A hc β₁ D[f] L₀ bW bS stD[f, hg] (F f) p) =
            physicalOffIntrinsicFrickeScreen R₀ σK
              (actualPiece A hc β₁ D[f] L₀ p (a.vertexEquiv.symm cap)).model.surface) ∧
      (∫⁻ X, ∫⁻ q, (∑ f : PlanarLabelBlocks n 1 (fun _ => k),
          originalOffFrickeInsideRootSum hc hs L₀ bW bS D[f] stD[f, hg] R₀ σK cap (F f) (k-2) X q)
          ∂WP.V5.Local.Representation.areaRootLaw (Γ₀ X) ∂wpProbability G g n) ≤
        ENNReal.ofReal (localFiniteCapArea (k-2)) *
        ∫⁻ x, ENNReal.ofReal (prelimitCapWaistDensity P g n k (x.val 0)) *
          ((K.kernel (oneWaistLengthFace k x) univ)⁻¹ * K.kernel (oneWaistLengthFace k x) σKᶜ)
            ∂orderedLengthMeasure 1 L₀ := by
  let hg : 2 ≤ g := by omega
  obtain ⟨F,hPhysical,_hMeas,hBound⟩ := actual_fixed_type_offFricke_star_mean_per_area_le
    hg hk hc bW bS hs L₀ hCapStable K σK hg₃ hvol hσK b hb
  refine ⟨F,hPhysical,?_⟩
  let a := (ENNReal.ofReal (physicalArea g n))⁻¹
  let U : ℝ≥0∞ := ENNReal.ofReal (localFiniteCapArea (k-2))
  have ha : a ≠ ⊤ := ENNReal.inv_ne_top.mpr
    (ENNReal.ofReal_ne_zero_iff.mpr (physicalArea_pos g n hs))
  change _ ≤ U * _
  apply le_trans ?_ (mul_le_mul_of_nonneg_left hBound zero_le)
  rw [←lintegral_const_mul' a _ ha,←lintegral_const_mul' U _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro X
  dsimp only
  rw [lintegral_finsetSum _ (fun f _ => measurable_originalOffFrickeInsideRootSum
    hc hs L₀ bW bS D[f] stD[f, hg] R₀ σK cap (F f) (k-2) X),
    Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun f _ =>
    originalOffFrickeInsideRootSum_areaRoot_le hc hs L₀ bW bS D[f] stD[f, hg] R₀ σK cap
      (F f) C (k-2) X hA)

end PlanarStars

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
