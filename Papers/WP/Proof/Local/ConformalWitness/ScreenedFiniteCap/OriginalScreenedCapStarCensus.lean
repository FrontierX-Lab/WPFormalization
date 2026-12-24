import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalScreenedFrameCapAreaSum
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalStarScreenedCapShapeIntegral

/-! Each original screened planar waist belongs to exactly one labelled
genuine cut, with the same physical cap piece used in both counts. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option warningAsError true
open Set MeasureTheory
open scoped MatrixGroups ENNReal BigOperators
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.Joint WP.V5.GenuineChildCut WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.Local.ConformalWitness.BadCapMultiplicity WP.V5.RawFibre
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.PositivePlanar WP.RandomGeometry
open WP.V5.OuterAssembly WP.V5.Local.FN WP.V5.Local.CutSlot
open WP.V5.ActualCutFibres WP.V5.Local.ParabolicMean

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
  (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W : ClassicalWPSource SB)
  (S : ClassicalBorderedSlices W) {g n : ℕ} (hs : WP.Stable g n)
  (j : ℕ) (hCap : WP.Stable 0 (j + 3))
  (Jcap : JointBorderedTypeSource (S.typeSource 0 (j + 3) hCap) (oneWaistFace (j + 2)))
  (σ : Set (TotalModuli (W.typeData 0 (j + 3) hCap).referencePeripheral (oneWaistFace (j + 2))))

local notation "ref" => ClassicalWPTypeSource.referencePeripheral (W.typeData 0 (j + 3) hCap)
local notation "ℓ" => WP.V5.Stage1.CoherentLift.chosenWPLift W g n hs
local notation "β" => sourceCuspEquivAtWPLift W g n hs
local notation "blocks" => PlanarLabelBlocks n 1 (fun _ => j+2)
local notation "D[" f "]" => generalPlanarStarCut g n 1 (fun _ => j+2) f
local notation "test[" f "," d "]" => screenedStarShapeTest W S f
  (by omega : 2 ≤ g) (by omega : 2 ≤ j+2) hCap σ d

set_option maxHeartbeats 3500000 in
-- The integral matches each physical cap with its unique labelled cut and preserves the count.
open scoped Classical in
/-- A single Borel sum simultaneously reads the original screened root
census and the actual labelled star cut disintegration. -/
theorem original_screened_frame_census_eq_star_integrals (hg₃ : 3 ≤ g)
    (d L t : ℝ) (ht : 0 ≤ t)
    (hA : 2 * ENNReal.ofReal (localFiniteCapArea j) < ENNReal.ofReal (physicalArea g n))
    (hσ : MeasurableSet σ) {m : ℕ}
    (b : Fin m → Deck (W.typeData 0 (j + 3) hCap).reference.val)
    (hb : Subgroup.closure (range b) = ⊤) :
    let areaKeep := ENNReal.ofReal (localFiniteCapArea j) -
      ENNReal.ofReal (((j : ℝ) + 2) * Real.exp (-t))
    ∃ U : G.Moduli g n (fun _ => 0) → ℝ≥0∞, Measurable U ∧
      (∀ X, (∫⁻ f, originalScreenedFrameCapCensus A hc W hs X ref σ j d L t f
        ∂normalizedFrameMeasure (SB.group g n hs X)) =
          (ENNReal.ofReal (physicalArea g n))⁻¹ * (areaKeep * U X)) ∧
      (∫⁻ X, U X ∂G.wpMeasure g n (fun _ => 0)) =
        (n.choose (j + 2) : ℝ≥0∞) *
          ∫⁻ x : PositiveLengths 1, if d ≤ x.val 0 then ENNReal.ofReal (x.val 0) *
            (ENNReal.ofReal (oneBoundaryEnd P g (n-(j + 2)) (x.val 0)) *
              ∫⁻ Y, if totalModuliScalar ref (offIntrinsicFrickeScreen ref σ)
                (offIntrinsicFrickeScreen_conjugate ref σ) (oneWaistFace (j + 2)) Y = 0
                then (1 : ℝ≥0∞) else 0 ∂Jcap.kernel (oneWaistLengthFace (j + 2) x))
            else 0 ∂orderedLengthMeasure 1 L := by
  have hEach (f : blocks) :=
    actual_star_screened_cap_shape_integral W S f (by omega : 2 ≤ g) (by omega : 2 ≤ j+2)
      hCap Jcap σ hs hg₃ d L hσ b hb
  dsimp only at hEach
  choose F hDecode hMeas hIntegral using hEach
  let U (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
    ∑ f : blocks, screenedStarShapeSumAtWPLift W S f
      (by omega : 2 ≤ g) (by omega : 2 ≤ j+2) hs L (F f) test[f, d] X
  refine ⟨U,Finset.measurable_sum _ (fun f _ => hMeas f),?_,?_⟩
  · intro X
    let B := A.model g n X
    let lift := ℓ X
    let Δ (ω : Window B 1 L) := descriptor B (hc g n X) lift (β X) ω
    let V := OriginalPlanarCapWindow A hc W hs X j L
    have hArea : 2 * ENNReal.ofReal (localFiniteCapArea j) < area (SB.group g n hs X) univ := by
      rw [SB.actualArea g n hs X]
      exact hA
    obtain ⟨i,_,hUnique,hFrame⟩ := original_screened_frame_census_integral_eq_cap_shape_sum
      A hc W hs X (by omega : 2 ≤ g) j d L t ht hArea ref σ
    rw [hFrame,SB.actualArea g n hs X]
    apply congrArg ((ENNReal.ofReal (physicalArea g n))⁻¹ * ·)
    apply congrArg (fun z : ℝ≥0∞ =>
      (ENNReal.ofReal (localFiniteCapArea j) - ENNReal.ofReal (((j : ℝ) + 2) * Real.exp (-t))) * z)
    let mark (s : V) : ℝ≥0∞ :=
      if d ≤ B.curves.length (s.val.val 0) ∧
        physicalOffIntrinsicFrickeScreen ref σ
          (piece B (hc g n X) lift (β X) s.val (i s)).model.surface = 0
        then 1 else 0
    let allMark (ω : Window B 1 L) : ℝ≥0∞ :=
      if h : planarClass (j + 2) (Δ ω) then mark ⟨ω,h⟩ else 0
    change ∑ s : V, mark s = U X
    have hSub : ∑ s : V, mark s =
        ∑ ω ∈ (Finset.univ : Finset (Window B 1 L)).filter
          (fun ω => planarClass (j + 2) (Δ ω)), allMark ω := by
      calc
        _ = ∑ s : V, allMark s.val :=
            Finset.sum_congr rfl (fun s _ => (dite_eq_left s.property).symm)
        _ = _ := (Finset.sum_subtype
          (p := fun ω : Window B 1 L => planarClass (j + 2) (Δ ω)) _
          (fun ω => by simp only [Finset.mem_filter,Finset.mem_univ,true_and]) allMark).symm
    rw [hSub,Finset.sum_filter]
    simp only [U,screenedStarShapeSumAtWPLift,tsum_fintype]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ω _
    change (if planarClass (j + 2) (Δ ω) then allMark ω else 0) =
      ∑ f : blocks, if h : Nonempty ((Δ ω).Isomorphism D[f]) then
        test[f, d] (screenedStarDecodeAtWPLift W S f
          (by omega : 2 ≤ g) (by omega : 2 ≤ j+2) hs L (F f) ⟨X,ω,h⟩) else 0
    by_cases hp : planarClass (j + 2) (Δ ω)
    · have hLabel : ∃! f : blocks, Nonempty ((Δ ω).Isomorphism D[f]) :=
        actual_planar_waist_unique_star_label
        (by omega : 2 ≤ g) hc W hs L X ω hp
      obtain ⟨f,hf,hfUnique⟩ := hLabel
      rw [ite_eq_left hp,show allMark ω = mark ⟨ω,hp⟩ from dite_eq_left hp,Finset.sum_eq_single f]
      · rw [dite_eq_left hf]
        obtain ⟨a,ha⟩ := hDecode f ⟨X,ω,hf⟩
        rw [ha]
        have hg₀ : (Δ ω).genus (a.vertexEquiv.symm (Fin.succ (0 : Fin 1))) = 0 := by
          calc
            _ = (D[f]).genus (Fin.succ (0 : Fin 1)) := by
              change (actualDescriptorAtLift A hc ℓ β D[f] L ⟨X,ω,hf⟩).genus
                (a.vertexEquiv.symm (Fin.succ (0 : Fin 1))) = _
              simpa only [Equiv.apply_symm_apply] using
                (a.genus_eq (a.vertexEquiv.symm (Fin.succ (0 : Fin 1)))).symm
            _ = 0 := by simp only [generalPlanarStarCut,Fin.succ_ne_zero,ite_false]
        have hSame : a.vertexEquiv.symm (Fin.succ (0 : Fin 1)) = i ⟨ω,hp⟩ :=
          hUnique ⟨ω,hp⟩ _ hg₀
        change mark ⟨ω,hp⟩ =
          (if d ≤ B.curves.length (ω.val 0) ∧
            physicalOffIntrinsicFrickeScreen ref σ
              (piece B (hc g n X) lift (β X) ω
                (a.vertexEquiv.symm (Fin.succ (0 : Fin 1)))).model.surface = 0
            then (1 : ℝ≥0∞) else 0)
        rw [hSame]
      · intro q _ hne
        exact dite_eq_right (fun hq => hne (hfUnique q hq))
      · simp only [Finset.mem_univ,not_true_eq_false,IsEmpty.forall_iff]
    · rw [ite_eq_right hp]
      symm
      apply Finset.sum_eq_zero
      intro f _
      apply dite_eq_right
      rintro ⟨a⟩
      exact hp ⟨f.labelSet 0,
        (a.planarSide 0 (f.labelSet 0)).2
          (generalPlanarStarCut_planarSide g n 1 (fun _ => j+2) f 0),
        f.labelSet_card 0⟩
  · have hCard : Fintype.card blocks = n.choose (j + 2) := by
      have h := planarLabelBlocks_card n 1 (fun _ => j+2)
      rw [Fin.prod_univ_one,Fin.sum_univ_one,Nat.descFactorial_eq_factorial_mul_choose,
        mul_comm (j + 2).factorial (n.choose (j + 2))] at h
      exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (j + 2)) h
    simp only [U,lintegral_finsetSum _ (fun f _ => hMeas f),hIntegral,
      Finset.sum_const,Finset.card_univ,hCard,nsmul_eq_mul]

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
