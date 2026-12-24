import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalCutCapMarkProduct
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalStarOffScreen
import Papers.WP.Proof.Local.RawRootedFibre.SourceLabels

/-! Exact one-waist disintegration with the original intrinsic cap screen
and the original lower and upper bounds on the physical waist. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped MatrixGroups ENNReal BigOperators
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.CutSlot WP.V5.GenuineChildCut
open WP.V5.Local.ConformalWitness.FiniteCuspCap WP.V5.Local.ConformalWitness.BadCapMultiplicity
open WP.V5.RawFibre WP.V5.OuterAssembly WP.V5.CutEdgeReindex WP.V5.ActualCutFibres
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.PositivePlanar WP.RandomGeometry

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (S : ClassicalBorderedSlices W)
  {g n k : ℕ} (lab : PlanarLabelBlocks n 1 (fun _ => k)) (hg : 2 ≤ g) (hk : 2 ≤ k)

local notation "D" => generalPlanarStarCut g n 1 (fun _ => k) lab
local notation "cap" => Fin.succ (0 : Fin 1)
local notation "st" => generalPlanarStarCut_stable g n 1 (fun _ => k) lab hg (fun _ => hk)

open scoped Classical in
private theorem starScreenCap_genus : (D).genus cap = 0 := by
  simp only [generalPlanarStarCut, Fin.succ_ne_zero, ite_false]

open scoped Classical in
include hg in
private theorem starScreenCap_unique (c : Fin (D).components) (h : (D).genus c = (D).genus cap) :
    c = cap := by
  rw [starScreenCap_genus lab] at h
  have hZero : c ≠ (0 : Fin 2) := by
    intro hc
    rw [hc] at h
    have hGone : g = 0 := h
    omega
  apply Fin.ext
  have hBound : c.val < 2 := c.isLt
  have hNonzero : c.val ≠ 0 := fun he => hZero (Fin.ext he)
  change c.val = 1
  omega

set_option maxHeartbeats 3000000 in
-- The exterior mass computes the measure of the labelled hub and reindexes its length vector.
open scoped Classical in
include hg hk in
private theorem screened_star_exterior_mass (x : PositiveLengths 1) :
    (∏ i ∈ Finset.univ.erase cap, G.wpMeasure ((D).genus i) ((D).boundaryCount i)
      ((D).boundaryLengths x.val i) univ) =
      ENNReal.ofReal (oneBoundaryEnd P g (n-k) (x.val 0)) := by
  let hub : Fin (D).components := (0 : Fin 2)
  have hEraseFin : (Finset.univ : Finset (Fin 2)).erase (Fin.succ (0 : Fin 1)) = {0} := by decide
  have hErase : (Finset.univ : Finset (Fin (D).components)).erase cap = {hub} := hEraseFin
  rw [hErase, Finset.prod_singleton]
  have hMass :=
    G.finite_volume ((D).genus hub) ((D).boundaryCount hub) ((D).boundaryLengths x.val hub)
    (st hub) (cutLengthFace D x hub).nonnegative
  rw [← ENNReal.ofReal_toReal hMass]
  congr 1
  have hV :=
    generalPlanarStar_root_volume P G g n 1 (fun _ => k) lab hg x.val (fun i => (x.property i).le)
  refine hV.trans ?_
  have hVec : x.val = (fun _ : Fin 1 => x.val 0) :=
    funext fun i => congrArg x.val (Subsingleton.elim i 0)
  calc
    _ = oneBoundaryEnd P g (n - ∑ _ : Fin 1, k) (x.val 0) := by
      unfold oneBoundaryEnd generalPlanarStarRootLengths
      exact congrArg (fun y : Fin 1 → ℝ =>
        WP.boundaryVolumeModel P g (n - (∑ _ : Fin 1, k) + 1) (Fin.append (fun _ => 0) y)) hVec
    _ = _ := by rw [Fin.sum_univ_one]

set_option maxHeartbeats 3000000 in
-- The proof elaborates the dependent child product with its original normalized WP measure.
open scoped Classical in
private theorem screened_star_child_mass_reindex {a : ℕ}
    (ha : cuspCount D cap = a) (hStable : WP.Stable 0 (a + 1))
    (Jcap : JointBorderedTypeSource (S.typeSource 0 (a + 1) hStable) (oneWaistFace a))
    (σ : Set (TotalModuli (W.typeData 0 (a + 1) hStable).referencePeripheral (oneWaistFace a)))
    (hσ : MeasurableSet σ) {m : ℕ}
    (b : Fin m → Deck (W.typeData 0 (a + 1) hStable).reference.val)
    (hb : Subgroup.closure (range b) = ⊤) (x : PositiveLengths 1) :
    let ref := (W.typeData 0 (a + 1) hStable).referencePeripheral
    (∫⁻ Y : PieceTuple (G:=G) D x.val,
        if cutOffIntrinsicFrickeScreen ref σ W S D st cap ⟨x,Y⟩ = 0 then (1 : ℝ≥0∞) else 0
          ∂pieceWP (G:=G) D x.val) =
        ENNReal.ofReal (oneBoundaryEnd P g (n-k) (x.val 0)) *
          ∫⁻ X, if totalModuliScalar ref (offIntrinsicFrickeScreen ref σ)
            (offIntrinsicFrickeScreen_conjugate ref σ) (oneWaistFace a) X = 0 then (1 : ℝ≥0∞) else 0
              ∂Jcap.kernel (oneWaistLengthFace a x) := by
  subst a
  dsimp only
  let sides : Fin 1 ≃ CarrierSide D cap :=
    (Equiv.ofUnique (Fin 1) Unit).trans (generalPlanarStarLeafEdgeEquiv g n 1 (fun _ => k) lab 0)
  rw [actual_one_edge_cutOnFricke_child_product_eq_mark_mass W S D st x cap
    (starScreenCap_genus lab) sides hStable Jcap σ b hb hσ]
  exact congrArg (fun volume : ℝ≥0∞ => volume * _) (screened_star_exterior_mass (G:=G) lab hg hk x)

variable (hCap : WP.Stable 0 (k + 1))
  (Jcap : JointBorderedTypeSource (S.typeSource 0 (k + 1) hCap) (oneWaistFace k))
  (σ : Set (TotalModuli (W.typeData 0 (k + 1) hCap).referencePeripheral (oneWaistFace k)))

local notation "ref" => ClassicalWPTypeSource.referencePeripheral (W.typeData 0 (k + 1) hCap)

open scoped Classical in
/-- The actual marked shape test on an original cut, including the lower
endpoint on the same first physical edge. -/
def screenedStarShapeTest (d : ℝ) (p : CutModuli (W0 := W) («D» := D) S st) : ℝ≥0∞ :=
  if d ≤ p.1.val 0 ∧ cutOffIntrinsicFrickeScreen ref σ W S D st cap p = 0 then 1 else 0

local notation "wpLift[" hs "]" => WP.V5.Stage1.CoherentLift.chosenWPLift W g n hs
local notation "wpLabels[" hs "]" => sourceCuspEquivAtWPLift W g n hs

open scoped Classical in
/-- The original child moduli point from the actual lengths and the same
physical family of child surfaces. -/
def screenedStarDecodeAtWPLift (hs : WP.Stable g n) (L : ℝ)
    (F : ∀ p : ActualPointAtLift A hc wpLift[hs] wpLabels[hs] D L,
      PieceTuple (G := G) D (actualLengthsAtLift A hc wpLift[hs] wpLabels[hs] D L p).val)
    (p : ActualPointAtLift A hc wpLift[hs] wpLabels[hs] D L) :
    CutModuli (W0 := W) («D» := D) S st :=
  ⟨actualLengthsAtLift A hc wpLift[hs] wpLabels[hs] D L p, F p⟩

open scoped Classical in
/-- Count the same original physical windows once with the same decoder. -/
def screenedStarShapeSumAtWPLift (hs : WP.Stable g n) (L : ℝ)
    (F : ∀ p : ActualPointAtLift A hc wpLift[hs] wpLabels[hs] D L,
      PieceTuple (G := G) D (actualLengthsAtLift A hc wpLift[hs] wpLabels[hs] D L p).val)
    (test : CutModuli (W0 := W) («D» := D) S st → ℝ≥0∞)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ := by
  classical
  exact ∑' ω : Window (A.model g n X) 1 L,
    if h : Nonempty ((descriptor (A.model g n X) (hc g n X)
      (wpLift[hs] X) (wpLabels[hs] X) ω).Isomorphism D)
    then test (screenedStarDecodeAtWPLift W S lab hg hk hs L F ⟨X,ω,h⟩)
    else 0

open scoped Classical in
theorem screenedStarShapeSumAtWPLift_eq (hs : WP.Stable g n) (L : ℝ)
    (F : ∀ p : ActualPointAtLift A hc wpLift[hs] wpLabels[hs] D L,
      PieceTuple (G := G) D (actualLengthsAtLift A hc wpLift[hs] wpLabels[hs] D L p).val)
    (test : CutModuli (W0 := W) («D» := D) S st → ℝ≥0∞) :
    screenedStarShapeSumAtWPLift W S lab hg hk hs L F test =
      trueShapeSum A hc (sourceCuspEquiv W g n hs) D L W S st F test := rfl

set_option maxHeartbeats 3000000 in
-- The original disintegration uses the marked child classifier and its measure.
open scoped Classical in
/-- Each actual labelled planar waist has the exact marked cut integral
on the genuine independent length and original WP child family. -/
private theorem actual_star_screened_cap_shape_integral_at_original_lift
    (hs : WP.Stable g n) (hg₃ : 3 ≤ g) (d L : ℝ)
    (hσ : MeasurableSet σ) {m : ℕ} (b : Fin m → Deck (W.typeData 0 (k + 1) hCap).reference.val)
    (hb : Subgroup.closure (range b) = ⊤) :
    let β := sourceCuspEquiv W g n hs
    let test := screenedStarShapeTest W S lab hg hk hCap σ d
    ∃ F : ∀ p : ActualPoint A hc β D L,
        PieceTuple (G:=G) D (actualLengths A hc β D L p).val,
      (∀ p : ActualPoint A hc β D L,
        ∃ a : MulticurveCutData.Isomorphism (actualDescriptor A hc β D L p) D,
          test (decode A hc β D L W S st F p) =
            if d ≤ (actualLengths A hc β D L p).val 0 ∧
              physicalOffIntrinsicFrickeScreen ref σ
                (actualPiece A hc β D L p (a.vertexEquiv.symm cap)).model.surface = 0
            then 1 else 0) ∧
      Measurable (trueShapeSum A hc β D L W S st F test) ∧
      (∫⁻ X, trueShapeSum A hc β D L W S st F test X ∂G.wpMeasure g n (fun _ => 0)) =
        ∫⁻ x : PositiveLengths 1,
          if d ≤ x.val 0 then ENNReal.ofReal (x.val 0) *
            (ENNReal.ofReal (oneBoundaryEnd P g (n-k) (x.val 0)) *
              ∫⁻ Y, if totalModuliScalar ref (offIntrinsicFrickeScreen ref σ)
                (offIntrinsicFrickeScreen_conjugate ref σ) (oneWaistFace k) Y = 0
                then (1 : ℝ≥0∞) else 0
                  ∂Jcap.kernel (oneWaistLengthFace k x))
          else 0 ∂orderedLengthMeasure 1 L := by
  let β := sourceCuspEquiv W g n hs
  let test := screenedStarShapeTest W S lab hg hk hCap σ d
  let off := cutOffIntrinsicFrickeScreen ref σ W S D st cap
  have hMeasLength : Measurable (fun p : CutModuli (W0 := W) («D» := D) S st => p.1.val 0) :=
    (measurable_pi_apply 0).comp
      (measurable_fst.comp (comap_measurable (cutModuliToTotal W S D st)))
  have hMeasOff : Measurable off :=
    measurable_cutOffIntrinsicFrickeScreen ref σ W S D st b hb hσ cap
  have hMeas : Measurable test :=
    Measurable.ite ((measurableSet_Ici.preimage hMeasLength).inter
      (measurableSet_eq_fun hMeasOff measurable_const)) measurable_const measurable_const
  have hInv : InvariantObservable W S D st test := by
    intro t u hRel
    have hOff :=
      cutOffIntrinsicFrickeScreen_invariant ref σ W S D st cap
        (starScreenCap_unique lab hg) t u hRel
    have hLength := congrArg (fun x : Fin 1 → ℝ => x 0) hRel.1
    change (if d ≤ t.1.val 0 ∧ off t = 0 then (1 : ℝ≥0∞) else 0) =
      (if d ≤ u.1.val 0 ∧ off u = 0 then 1 else 0)
    rw [hLength,show off t = off u from hOff]
  have h11 : (g,n) ≠ (1,1) := fun h => by have := congrArg Prod.fst h; omega
  have h20 : (g,n) ≠ (2,0) := fun h => by have := congrArg Prod.fst h; omega
  obtain ⟨F,hF,hIntegral⟩ := WP.V5.ReindexedCut.actual_genuine_child_integration
    A hc W S D L β st hs (sourceCuspEquiv_labels W g n hs) h11 h20
    (generalPlanarStarCut_connected g n 1 (fun _ => k) lab)
    (generalPlanarStarCut_euler g n 1 (fun _ => k) lab)
  obtain ⟨hBorel,_,hInt⟩ := hIntegral test hMeas hInv
  refine ⟨F,?_,hBorel,?_⟩
  · intro p
    obtain ⟨a,hCut⟩ := cutOffIntrinsicFrickeScreen_decode ref σ W S D st hc L β F hF cap p
    refine ⟨a,?_⟩
    change (if d ≤ (actualLengths A hc β D L p).val 0 ∧
      cutOffIntrinsicFrickeScreen ref σ W S D st cap (decode A hc β D L W S st F p) = 0
        then (1 : ℝ≥0∞) else 0) = _
    rw [hCut]
  rw [hInt,generalPlanarStarCut_orientation_index g n 1 (fun _ => k) lab (by omega),
    Nat.cast_one,inv_one,one_mul]
  apply lintegral_congr
  intro x
  rw [Fin.prod_univ_one]
  have hCusp : cuspCount D cap = k := by
    rw [cuspCount_eq]
    exact (Fintype.card_congr (generalPlanarStarLeafCuspEquiv g n 1 (fun _ => k) lab 0).symm).trans
      (Fintype.card_fin k)
  by_cases hd : d ≤ x.val 0
  · have hx : ∀ Y : PieceTuple (G:=G) D x.val, test ⟨x,Y⟩ =
        if cutOffIntrinsicFrickeScreen ref σ W S D st cap ⟨x,Y⟩ = 0 then (1 : ℝ≥0∞) else 0 := by
      intro Y
      simp only [test,screenedStarShapeTest,hd,true_and]
    rw [lintegral_congr hx,
        screened_star_child_mass_reindex W S lab hg hk hCusp hCap Jcap σ hσ b hb x,
      ite_eq_left hd, mul_comm]
  · simp only [test,screenedStarShapeTest,hd,false_and,ite_false,lintegral_zero,zero_mul]

set_option maxHeartbeats 3000000 in
-- The certified lift is definitionally equal to the lift in the original cut integral.
open scoped Classical in
/-- The same labelled star integral read with the original WP lift and
the same original peripheral catalogue. -/
theorem actual_star_screened_cap_shape_integral
    (hs : WP.Stable g n) (hg₃ : 3 ≤ g) (d L : ℝ)
    (hσ : MeasurableSet σ) {m : ℕ} (b : Fin m → Deck (W.typeData 0 (k + 1) hCap).reference.val)
    (hb : Subgroup.closure (range b) = ⊤) :
    let test := screenedStarShapeTest W S lab hg hk hCap σ d
    ∃ F : ∀ p : ActualPointAtLift A hc wpLift[hs] wpLabels[hs] D L,
        PieceTuple (G:=G) D (actualLengthsAtLift A hc wpLift[hs] wpLabels[hs] D L p).val,
      (∀ p : ActualPointAtLift A hc wpLift[hs] wpLabels[hs] D L,
        ∃ a : MulticurveCutData.Isomorphism
            (actualDescriptorAtLift A hc wpLift[hs] wpLabels[hs] D L p) D,
          test (screenedStarDecodeAtWPLift W S lab hg hk hs L F p) =
            if d ≤ (actualLengthsAtLift A hc wpLift[hs] wpLabels[hs] D L p).val 0 ∧
              physicalOffIntrinsicFrickeScreen ref σ
                (actualPieceAtLift A hc wpLift[hs] wpLabels[hs] D L p
                  (a.vertexEquiv.symm cap)).model.surface = 0
            then 1 else 0) ∧
      Measurable (screenedStarShapeSumAtWPLift W S lab hg hk hs L F test) ∧
      (∫⁻ X, screenedStarShapeSumAtWPLift W S lab hg hk hs L F test X
          ∂G.wpMeasure g n (fun _ => 0)) =
        ∫⁻ x : PositiveLengths 1,
          if d ≤ x.val 0 then ENNReal.ofReal (x.val 0) *
            (ENNReal.ofReal (oneBoundaryEnd P g (n-k) (x.val 0)) *
              ∫⁻ Y, if totalModuliScalar ref (offIntrinsicFrickeScreen ref σ)
                (offIntrinsicFrickeScreen_conjugate ref σ) (oneWaistFace k) Y = 0
                then (1 : ℝ≥0∞) else 0
                  ∂Jcap.kernel (oneWaistLengthFace k x))
          else 0 ∂orderedLengthMeasure 1 L :=
  actual_star_screened_cap_shape_integral_at_original_lift W S lab hg hk hCap Jcap
    σ hs hg₃ d L hσ b hb

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
