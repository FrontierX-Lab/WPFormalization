import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalCutFrickeMask
import Papers.WP.Proof.RandomGeometry.GeneralPlanarStarVolume
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalCandidateCount
import Papers.WP.Proof.RandomGeometry.PlanarCutTreeStar

/-! The physical fixed-type compact error on the original labelled
separating-waist cut catalogue. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory
open scoped Classical BigOperators ENNReal MatrixGroups UpperHalfPlane
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Joint
open WP.V5.GenuineChildCut WP.V5.Local.CutSlot WP.V5.Stage1.CompactCapRoot
open WP.V5.Local.ConformalWitness.FiniteCuspCap WP.V5.Stage1.PositivePlanar
open WP.V5.Local.ConformalWitness.BadCapMultiplicity WP.V5.Stage1.CoherentLift
open WP.V5.Local.ParabolicMean
open WP.V5.Stage1.TrueCutRecording WP.Geometry.HyperbolicCusps
open WP.V5.RawFibre WP.V5.CutEdgeReindex WP.V5.OuterAssembly
open WP.RandomGeometry

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
  {g n k : ℕ} (f : PlanarLabelBlocks n 1 (fun _ => k))
  (hg : 2 ≤ g) (hk : 2 ≤ k)

local notation "D" => generalPlanarStarCut g n 1 (fun _ => k) f
local notation "cap" => Fin.succ (0 : Fin 1)
local notation "hub" => (0 : Fin 2)
local notation "stD" => generalPlanarStarCut_stable g n 1 (fun _ => k) f hg (fun _ => hk)

private theorem star_cap_genus_zero : (D).genus cap = 0 := by
  simp only [generalPlanarStarCut, Fin.succ_ne_zero, ite_false]

include hg in
private theorem star_only_cap_genus_zero (c : Fin (D).components) (h : (D).genus c = (D).genus cap) :
    c = cap := by
  rw [star_cap_genus_zero f] at h
  have hne : c ≠ hub := by
    intro hc
    rw [hc] at h
    have : g = 0 := h
    omega
  apply Fin.eq_of_val_eq
  have hv := c.isLt
  change c.val < 2 at hv
  have h₀ : c.val ≠ 0 := fun h₀ => hne (Fin.eq_of_val_eq h₀)
  change c.val = 1
  omega

private def star_cap_halfSide : Fin 1 ≃ CarrierSide D cap :=
  (Equiv.ofUnique (Fin 1) Unit).trans (generalPlanarStarLeafEdgeEquiv g n 1 (fun _ => k) f 0)

private theorem star_cap_cuspCount : cuspCount D cap = k := by
  rw [cuspCount_eq]
  exact (Fintype.card_congr (generalPlanarStarLeafCuspEquiv g n 1 (fun _ => k) f 0).symm).trans
    (Fintype.card_fin k)

private theorem finTwo_remove_cap :
    (Finset.univ : Finset (Fin 2)).erase (Fin.succ (0 : Fin 1)) = {0} := by
  decide

include hg hk in
private theorem star_exterior_mass (x : PositiveLengths 1) :
    (∏ j ∈ Finset.univ.erase cap,
      G.wpMeasure ((D).genus j) ((D).boundaryCount j) ((D).boundaryLengths x.val j) univ) =
      ENNReal.ofReal (oneBoundaryEnd P g (n-k) (x.val 0)) := by
  have hErase : (Finset.univ : Finset (Fin (D).components)).erase cap = {hub} := by
    exact finTwo_remove_cap
  rw [hErase,Finset.prod_singleton]
  have hMass := G.finite_volume ((D).genus hub) ((D).boundaryCount hub) ((D).boundaryLengths x.val hub)
    (stD hub) (cutLengthFace D x hub).nonnegative
  rw [← ENNReal.ofReal_toReal hMass]
  congr 1
  have hV := generalPlanarStar_root_volume P G g n 1 (fun _ => k) f hg x.val (fun i => (x.property i).le)
  refine hV.trans ?_
  have hVec : x.val = (fun _ : Fin 1 => x.val 0) :=
    funext (fun i => congrArg x.val (Subsingleton.elim i 0))
  calc
    _ = oneBoundaryEnd P g (n - ∑ _ : Fin 1, k) (x.val 0) := by
      unfold oneBoundaryEnd generalPlanarStarRootLengths
      exact congrArg (fun y : Fin 1 → ℝ =>
        boundaryVolumeModel P g (n - (∑ _ : Fin 1, k) + 1) (Fin.append (fun _ => 0) y)) hVec
    _ = _ := by rw [Fin.sum_univ_one]

private theorem actual_star_cutOffFricke_child_bound_reindex {a : ℕ}
    (ha : cuspCount D cap = a) (hStable : WP.Stable 0 (a+1))
    (J : JointBorderedTypeSource (S.typeSource 0 (a+1) hStable) (oneWaistFace a))
    (σ : Set (TotalModuli (W0.typeData 0 (a+1) hStable).referencePeripheral (oneWaistFace a)))
    (hσ : MeasurableSet σ) {m : ℕ}
    (b : Fin m → Deck (W0.typeData 0 (a+1) hStable).reference.val)
    (hb : Subgroup.closure (range b) = ⊤) (x : PositiveLengths 1) :
    (∫⁻ Y : PieceTuple (G:=G) D x.val,
      cutOffIntrinsicFrickeScreen (W0.typeData 0 (a+1) hStable).referencePeripheral σ
        W0 S D stD cap ⟨x,Y⟩ ∂pieceWP (G:=G) D x.val) ≤
        ENNReal.ofReal (oneBoundaryEnd P g (n-k) (x.val 0)) *
          J.kernel (oneWaistLengthFace a x) σᶜ := by
  subst a
  exact (actual_one_edge_cutOffFricke_child_product_bound W0 S stD x cap
    (star_cap_genus_zero f) (star_cap_halfSide f) hStable J σ hσ b hb).trans_eq
      (congrArg (fun K => K * J.kernel (oneWaistLengthFace (cuspCount D cap) x) σᶜ)
        (star_exterior_mass (G:=G) f hg hk x))

variable (hStable : WP.Stable 0 (k+1))
  (J : JointBorderedTypeSource (S.typeSource 0 (k+1) hStable) (oneWaistFace k))
  (σ : Set (TotalModuli (W0.typeData 0 (k+1) hStable).referencePeripheral (oneWaistFace k)))

local notation "ref" => ClassicalWPTypeSource.referencePeripheral (W0.typeData 0 (k+1) hStable)

/-- The actual isolated cap factor for each labelled one-waist cut.
The same genus-g exterior is exactly its original physical volume. -/
theorem actual_star_cutOffFricke_child_bound
    (hσ : MeasurableSet σ) {m : ℕ}
    (b : Fin m → Deck (W0.typeData 0 (k+1) hStable).reference.val)
    (hb : Subgroup.closure (range b) = ⊤) (x : PositiveLengths 1) :
    (∫⁻ Y : PieceTuple (G:=G) D x.val,
      cutOffIntrinsicFrickeScreen ref σ W0 S D stD cap ⟨x,Y⟩ ∂pieceWP (G:=G) D x.val) ≤
        ENNReal.ofReal (oneBoundaryEnd P g (n-k) (x.val 0)) *
          J.kernel (oneWaistLengthFace k x) σᶜ := by
  exact actual_star_cutOffFricke_child_bound_reindex W0 S f hg hk
    (star_cap_cuspCount f) hStable J σ hσ b hb x

variable (hcA : CompleteAmbient A)
  {B : SourceBundle A hcA}
  (W : ClassicalWPSource B) (Slices : ClassicalBorderedSlices W)
  (hs : WP.Stable g n) (L₀ : ℝ)
  (hCapStable : WP.Stable 0 (k+1))
  (K : JointBorderedTypeSource (Slices.typeSource 0 (k+1) hCapStable) (oneWaistFace k))
  (σK : Set (TotalModuli (W.typeData 0 (k+1) hCapStable).referencePeripheral (oneWaistFace k)))

local notation "β" => sourceCuspEquiv W g n hs
local notation "R" => ClassicalWPTypeSource.referencePeripheral (W.typeData 0 (k+1) hCapStable)
local notation "test" => cutOffIntrinsicFrickeScreen R σK W Slices D stD cap

/-- Every term of the original labelled star has the same fixed-type
physical length integral bound. The terms are actual cap deck tests. -/
theorem actual_star_offFricke_disintegration_le (hg₃ : 3 ≤ g)
    (hσK : MeasurableSet σK) {m : ℕ}
    (b : Fin m → Deck (W.typeData 0 (k+1) hCapStable).reference.val)
    (hb : Subgroup.closure (range b) = ⊤) :
    ∃ F : ∀ p : ActualPoint A hcA β D L₀,
      PieceTuple (G:=G) D (actualLengths A hcA β D L₀ p).val,
      (∀ p : ActualPoint A hcA β D L₀,
        ∃ a : MulticurveCutData.Isomorphism (actualDescriptor A hcA β D L₀ p) D,
          test (decode A hcA β D L₀ W Slices stD F p) =
            physicalOffIntrinsicFrickeScreen R σK
              (actualPiece A hcA β D L₀ p (a.vertexEquiv.symm cap)).model.surface) ∧
      Measurable (trueShapeSum A hcA β D L₀ W Slices stD F test) ∧
      (∫⁻ X, trueShapeSum A hcA β D L₀ W Slices stD F test X
        ∂G.wpMeasure g n (fun _ => 0)) ≤
        ∫⁻ x, ENNReal.ofReal (x.val 0) *
          (ENNReal.ofReal (oneBoundaryEnd P g (n-k) (x.val 0)) *
            K.kernel (oneWaistLengthFace k x) σKᶜ) ∂orderedLengthMeasure 1 L₀ := by
  have h11 : (g,n) ≠ (1,1) := fun h => by have := congrArg Prod.fst h; omega
  have h20 : (g,n) ≠ (2,0) := fun h => by have := congrArg Prod.fst h; omega
  obtain ⟨F,hPhysical,hMeas,hIntegral⟩ := actual_cutOffIntrinsicFrickeScreen_disintegration
    R σK W Slices D stD hcA L₀ β b hb hσK cap (star_only_cap_genus_zero f hg)
    hs (sourceCuspEquiv_labels W g n hs) h11 h20
    (generalPlanarStarCut_connected g n 1 (fun _ => k) f)
    (generalPlanarStarCut_euler g n 1 (fun _ => k) f)
  refine ⟨F,hPhysical,hMeas,?_⟩
  rw [hIntegral,generalPlanarStarCut_orientation_index g n 1 (fun _ => k) f (by omega),
    Nat.cast_one,inv_one,one_mul]
  apply lintegral_mono
  intro x
  change (∫⁻ Y : PieceTuple (G:=G) D x.val,
    test ⟨x,Y⟩ ∂pieceWP (G:=G) D x.val) * (∏ e : Fin 1, ENNReal.ofReal (x.val e)) ≤ _
  rw [Fin.prod_univ_one]
  exact (mul_le_mul_of_nonneg_right
    (actual_star_cutOffFricke_child_bound W Slices f hg hk hCapStable K σK hσK b hb x) zero_le).trans_eq
      (mul_comm _ _)

private theorem fixed_cap_label_block_count (n k : ℕ) :
    Fintype.card (PlanarLabelBlocks n 1 (fun _ => k)) = n.choose k := by
  have h := planarLabelBlocks_card n 1 (fun _ => k)
  rw [Fin.prod_univ_one,Fin.sum_univ_one,Nat.descFactorial_eq_factorial_mul_choose,
    mul_comm k.factorial (n.choose k)] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k) h

local notation "D[" a "]" => generalPlanarStarCut g n 1 (fun _ => k) a
local notation "stD[" a "]" => generalPlanarStarCut_stable g n 1 (fun _ => k) a hg (fun _ => hk)
local notation "test[" a "]" => cutOffIntrinsicFrickeScreen R σK W Slices D[a] stD[a] cap

omit f in
/-- The finite off-screen incidence is summed over exactly the original
cusp label blocks. The unnormalized mean has the exact binomial
coefficient, also when there are too few cusps for any cap of this type. -/
theorem actual_fixed_type_offFricke_star_mean_le (hg₃ : 3 ≤ g)
    (hσK : MeasurableSet σK) {m : ℕ}
    (b : Fin m → Deck (W.typeData 0 (k+1) hCapStable).reference.val)
    (hb : Subgroup.closure (range b) = ⊤) :
    ∃ F : ∀ (f : PlanarLabelBlocks n 1 (fun _ => k)) (p : ActualPoint A hcA β D[f] L₀),
      PieceTuple (G:=G) D[f] (actualLengths A hcA β D[f] L₀ p).val,
      (∀ (f : PlanarLabelBlocks n 1 (fun _ => k)) (p : ActualPoint A hcA β D[f] L₀),
        ∃ a : MulticurveCutData.Isomorphism (actualDescriptor A hcA β D[f] L₀ p) D[f],
          test[f] (decode A hcA β D[f] L₀ W Slices stD[f] (F f) p) =
            physicalOffIntrinsicFrickeScreen R σK
              (actualPiece A hcA β D[f] L₀ p (a.vertexEquiv.symm cap)).model.surface) ∧
      Measurable (fun X => ∑ f : PlanarLabelBlocks n 1 (fun _ => k),
        trueShapeSum A hcA β D[f] L₀ W Slices stD[f] (F f) test[f] X) ∧
      (∫⁻ X, (∑ f : PlanarLabelBlocks n 1 (fun _ => k),
        trueShapeSum A hcA β D[f] L₀ W Slices stD[f] (F f) test[f] X)
        ∂G.wpMeasure g n (fun _ => 0)) ≤
        ((n.choose k : ℕ) : ℝ≥0∞) *
          ∫⁻ x, ENNReal.ofReal (x.val 0) *
            (ENNReal.ofReal (oneBoundaryEnd P g (n-k) (x.val 0)) *
              K.kernel (oneWaistLengthFace k x) σKᶜ) ∂orderedLengthMeasure 1 L₀ := by
  have hEach (f : PlanarLabelBlocks n 1 (fun _ => k)) :=
    actual_star_offFricke_disintegration_le f hg hk hcA W Slices hs L₀ hCapStable K σK hg₃ hσK b hb
  choose F hPhysical hMeas hBound using hEach
  refine ⟨F,hPhysical,Finset.measurable_sum _ (fun f _ => hMeas f),?_⟩
  rw [lintegral_finsetSum _ (fun f _ => hMeas f)]
  refine (Finset.sum_le_sum (fun f _ => hBound f)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,fixed_cap_label_block_count,nsmul_eq_mul]

omit f in
/-- The true normalized fixed cap kernel has the same full cap volume
as the original one-waist coefficient, with the actual positive length. -/
theorem original_one_waist_kernel_mass (x : PositiveLengths 1) :
    K.kernel (oneWaistLengthFace k x) univ =
      ENNReal.ofReal (oneBoundaryEnd P 0 k (x.val 0)) := by
  let L := oneWaistLengthFace k x
  let S₀ := Slices.typeSource 0 (k+1) hCapStable
  change K.kernel L univ = _
  rw [K.kernel_at,Measure.map_apply (measurable_moduliSlice R L) MeasurableSet.univ,preimage_univ]
  have hMeasure := congrArg (fun μ : Measure (G.Moduli 0 (k+1) L.val) => μ univ)
    (S₀.measure_map L.val L.nonnegative)
  change ((S₀.family.measure L.val L.nonnegative).map (S₀.toOriginal L.val L.nonnegative)) univ =
    G.wpMeasure 0 (k+1) L.val univ at hMeasure
  rw [Measure.map_apply (S₀.toOriginal L.val L.nonnegative).measurable MeasurableSet.univ,
    preimage_univ] at hMeasure
  change S₀.family.measure L.val L.nonnegative univ = _
  rw [hMeasure]
  rw [← ENNReal.ofReal_toReal (G.finite_volume _ _ _ hCapStable L.nonnegative)]
  congr 1
  change wpVolume G 0 (k+1) L.val = _
  rw [WP.Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ hCapStable L.nonnegative]
  have hVec : x.val = (fun _ : Fin 1 => x.val 0) :=
    funext (fun i => congrArg x.val (Subsingleton.elim i 0))
  unfold oneBoundaryEnd
  exact congrArg (fun y : Fin 1 → ℝ =>
    boundaryVolumeModel P 0 (k+1) (Fin.append (fun _ => 0) y)) hVec

private theorem oneBoundaryEnd_nonnegative (G : WeilPeterssonGeometry.{u,v} P)
    (q p : ℕ) (hst : WP.Stable q (p+1)) (L : ℝ) (hL : 0 ≤ L) :
    0 ≤ oneBoundaryEnd P q p L := by
  let U : Fin (p+1) → ℝ := Fin.append (fun _ : Fin p => 0) (fun _ : Fin 1 => L)
  have hU : ∀ i, 0 ≤ U i := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [U,Fin.append_left,le_refl]
    · intro j
      simpa only [U,Fin.append_right] using hL
  change 0 ≤ boundaryVolumeModel P q (p+1) U
  rw [← WP.Geometry.wpVolume_eq_boundaryVolumeModel P G q (p+1) U hst hU]
  exact ENNReal.toReal_nonneg

include hg hs in
omit f in
/-- The literal normalized cap density multiplied by the actual WP
complement ratio is exactly the scaled one-waist child-product bound. -/
theorem original_one_waist_normalized_mask_density (hvol : 0 < volumeModel P g n)
    (x : PositiveLengths 1) :
    ENNReal.ofReal (prelimitCapWaistDensity P g n k (x.val 0)) *
      ((K.kernel (oneWaistLengthFace k x) univ)⁻¹ * K.kernel (oneWaistLengthFace k x) σKᶜ) =
    (ENNReal.ofReal (physicalArea g n * volumeModel P g n))⁻¹ *
      ((n.choose k : ℝ≥0∞) * (ENNReal.ofReal (x.val 0) *
        (ENNReal.ofReal (oneBoundaryEnd P g (n-k) (x.val 0)) *
          K.kernel (oneWaistLengthFace k x) σKᶜ))) := by
  let μ := K.kernel (oneWaistLengthFace k x)
  by_cases hz : μ univ = 0
  · have hz' := measure_mono_null (s := σKᶜ) (t := univ) (subset_univ _) hz
    simp only [show K.kernel (oneWaistLengthFace k x) σKᶜ = 0 from hz',mul_zero]
  have hc := original_one_waist_kernel_mass hcA W Slices hCapStable K x
  have hf : ENNReal.ofReal (oneBoundaryEnd P 0 k (x.val 0)) ≠ 0 := hc ▸ hz
  have hDen := mul_pos (physicalArea_pos g n hs) hvol
  have hL := (x.property 0).le
  have hCap := oneBoundaryEnd_nonnegative G 0 k hCapStable (x.val 0) hL
  have hExt := oneBoundaryEnd_nonnegative G g (n-k) (by unfold WP.Stable; omega) (x.val 0) hL
  unfold prelimitCapWaistDensity
  rw [hc,ENNReal.ofReal_div_of_pos hDen,div_eq_mul_inv,
    ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hL) hCap),
    ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) hL),
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  calc
    _ = (ENNReal.ofReal (physicalArea g n * volumeModel P g n))⁻¹ *
      ((n.choose k : ℝ≥0∞) * (ENNReal.ofReal (x.val 0) *
        (ENNReal.ofReal (oneBoundaryEnd P g (n-k) (x.val 0)) *
          ((ENNReal.ofReal (oneBoundaryEnd P 0 k (x.val 0)) *
             (ENNReal.ofReal (oneBoundaryEnd P 0 k (x.val 0)))⁻¹) * μ σKᶜ)))) := by
      ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel hf ENNReal.ofReal_ne_top,one_mul]

include hg hs in
omit f in
/-- Consume the original true-cut bound under the exact WP probability
and original hyperbolic area normalization. -/
theorem actual_offFricke_mean_per_area_of_true_cut_bound
    (hvol : 0 < volumeModel P g n) (U : G.Moduli g n (fun _ => 0) → ℝ≥0∞)
    (hU : (∫⁻ X, U X ∂G.wpMeasure g n (fun _ => 0)) ≤
      (n.choose k : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (x.val 0) *
        (ENNReal.ofReal (oneBoundaryEnd P g (n-k) (x.val 0)) *
          K.kernel (oneWaistLengthFace k x) σKᶜ) ∂orderedLengthMeasure 1 L₀) :
    (ENNReal.ofReal (physicalArea g n))⁻¹ * (∫⁻ X, U X ∂wpProbability G g n) ≤
      ∫⁻ x, ENNReal.ofReal (prelimitCapWaistDensity P g n k (x.val 0)) *
        ((K.kernel (oneWaistLengthFace k x) univ)⁻¹ * K.kernel (oneWaistLengthFace k x) σKᶜ)
          ∂orderedLengthMeasure 1 L₀ := by
  let d := ENNReal.ofReal (physicalArea g n * volumeModel P g n)
  let q : PositiveLengths 1 → ℝ≥0∞ := fun x => ENNReal.ofReal (x.val 0) *
    (ENNReal.ofReal (oneBoundaryEnd P g (n-k) (x.val 0)) *
      K.kernel (oneWaistLengthFace k x) σKᶜ)
  have hA := physicalArea_pos g n hs
  have hD : d⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr
    (ENNReal.ofReal_ne_zero_iff.mpr (mul_pos hA hvol))
  have hWP : G.wpMeasure g n (fun _ => 0) univ = ENNReal.ofReal (volumeModel P g n) := by
    rw [← ENNReal.ofReal_toReal (G.finite_volume g n _ hs (fun _ => le_rfl))]
    exact congrArg ENNReal.ofReal (WP.Geometry.cuspVolume_eq_volumeModel P G g n hs)
  have hScale : (ENNReal.ofReal (physicalArea g n))⁻¹ * (ENNReal.ofReal (volumeModel P g n))⁻¹ = d⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos hA,← ENNReal.ofReal_inv_of_pos hvol,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hA.le),← ENNReal.ofReal_inv_of_pos (mul_pos hA hvol)]
    congr 1
    field_simp
  rw [wpProbability,lintegral_smul_measure,smul_eq_mul,hWP,←mul_assoc,hScale]
  calc
    _ ≤ d⁻¹ * ((n.choose k : ℝ≥0∞) * ∫⁻ x, q x ∂orderedLengthMeasure 1 L₀) :=
      mul_le_mul_of_nonneg_left hU zero_le
    _ = ∫⁻ x, d⁻¹ * ((n.choose k : ℝ≥0∞) * q x) ∂orderedLengthMeasure 1 L₀ := by
      rw [lintegral_const_mul' _ _ hD,lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
    _ = _ := lintegral_congr (fun x =>
      (original_one_waist_normalized_mask_density hg hcA W Slices hs hCapStable K σK hvol x).symm)

omit f in
/-- The original fixed-type error under the exact area-normalized
WP law. Its right side is the actual compact-Fricke-fibre tail. -/
theorem actual_fixed_type_offFricke_star_mean_per_area_le (hg₃ : 3 ≤ g)
    (hvol : 0 < volumeModel P g n) (hσK : MeasurableSet σK) {m : ℕ}
    (b : Fin m → Deck (W.typeData 0 (k+1) hCapStable).reference.val)
    (hb : Subgroup.closure (range b) = ⊤) :
    ∃ F : ∀ (f : PlanarLabelBlocks n 1 (fun _ => k)) (p : ActualPoint A hcA β D[f] L₀),
      PieceTuple (G:=G) D[f] (actualLengths A hcA β D[f] L₀ p).val,
      (∀ (f : PlanarLabelBlocks n 1 (fun _ => k)) (p : ActualPoint A hcA β D[f] L₀),
        ∃ a : MulticurveCutData.Isomorphism (actualDescriptor A hcA β D[f] L₀ p) D[f],
          test[f] (decode A hcA β D[f] L₀ W Slices stD[f] (F f) p) =
            physicalOffIntrinsicFrickeScreen R σK
              (actualPiece A hcA β D[f] L₀ p (a.vertexEquiv.symm cap)).model.surface) ∧
      Measurable (fun X => ∑ f : PlanarLabelBlocks n 1 (fun _ => k),
        trueShapeSum A hcA β D[f] L₀ W Slices stD[f] (F f) test[f] X) ∧
      (ENNReal.ofReal (physicalArea g n))⁻¹ *
        (∫⁻ X, (∑ f : PlanarLabelBlocks n 1 (fun _ => k),
          trueShapeSum A hcA β D[f] L₀ W Slices stD[f] (F f) test[f] X)
          ∂wpProbability G g n) ≤
          ∫⁻ x, ENNReal.ofReal (prelimitCapWaistDensity P g n k (x.val 0)) *
            ((K.kernel (oneWaistLengthFace k x) univ)⁻¹ * K.kernel (oneWaistLengthFace k x) σKᶜ)
              ∂orderedLengthMeasure 1 L₀ := by
  obtain ⟨F,hPhysical,hMeas,hBound⟩ :=
    actual_fixed_type_offFricke_star_mean_le hg hk hcA W Slices hs L₀ hCapStable K σK hg₃ hσK b hb
  exact ⟨F,hPhysical,hMeas,
    actual_offFricke_mean_per_area_of_true_cut_bound hg hcA W Slices hs L₀ hCapStable K σK
      hvol _ hBound⟩

include hg in
omit f in
/-- Each actual one-waist planar candidate of cusp count k belongs to
precisely one of the original labelled separating stars. -/
theorem actual_planar_waist_unique_star_label (X : G.Moduli g n (fun _ => 0))
    (ω : Window (A.model g n X) 1 L₀)
    (hP : planarClass k
      (descriptor (A.model g n X) (hcA g n X)
        (chosenSourceLift (A.model g n X).surface) (β X) ω)) :
    ∃! q : PlanarLabelBlocks n 1 (fun _ => k),
      Nonempty (MulticurveCutData.Isomorphism
        (descriptor (A.model g n X) (hcA g n X)
          (chosenSourceLift (A.model g n X).surface) (β X) ω) D[q]) := by
  let Y := A.model g n X
  let l := chosenSourceLift Y.surface
  let Q := descriptor Y (hcA g n X) l (β X) ω
  have hE := WP.V5.Stage1.OriginalMarkedCut.cut_euler Y (hcA g n X) l
    (nativeTuple Y (hcA g n X) l ω) (nativeTuple_injective Y (hcA g n X) l ω)
    (nativeTuple_simple Y (hcA g n X) l ω) (nativeTuple_disjoint Y (hcA g n X) l ω)
    (β X) (A.topology g n X).2 (A.cusped g n X)
  rw [(A.topology g n X).1] at hE
  have hC : Q.ConnectedWithin Finset.univ := descriptor_connected Y (hcA g n X) l (β X) ω
  have hP' (i : Fin 1) : ∃ S : Finset (Fin n), Q.PlanarSide i S ∧ S.card = k := by
    rw [Fin.eq_zero i]
    exact hP
  obtain ⟨p,⟨e⟩⟩ := WP.RandomGeometry.PlanarCut.one_edge_exists_generalPlanarStar_iso Q
    (by omega : 1 ≤ g) rfl (fun _ => k) hC hE hP'
  refine ⟨p,⟨e.symm⟩,?_⟩
  rintro q ⟨a⟩
  exact generalPlanarStarCut_isomorphism_labels g n 1 (fun _ => k) q p (by omega)
    (a.symm.trans e.symm)

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
