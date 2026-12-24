import Papers.WP.Proof.Local.GenuineCutModuli.OriginalIdealTrinionArea
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReflectionFullPantsTopology
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualZeroSlice
import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsCatalogue.PeripheralCatalogue
import Papers.WP.Proof.Geometry.PrescribedPantsPrimitiveWords
import Papers.WP.Proof.Geometry.ActualCompleteGeometricPrimitiveCount

/-! A literal cofinite three-cusp reference pants group, supplied by the
three actual primitive parabolic words of the ideal reflection double. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory Matrix
open scoped UpperHalfPlane MatrixGroups Matrix Topology ENNReal

namespace WP.V5.Local.BorderedSource

open WP WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.FN
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Local.MarkedReference WP.V5.BoundaryRelabelProposal
open WP.Geometry.HyperbolicModel Axial AxisClassification ConvexDomain CompleteFiniteType
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCollar

private def idealTrinionFrameMatrices : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![!![1,-1;0,1], !![1,-1;1,0], !![-1,-(1/2);1,-(1/2)]]

private theorem idealTrinion_frame_val (i : Fin 3) :
    (idealTrinionFrames i).val = idealTrinionFrameMatrices i := by
  fin_cases i
  · rfl
  · change (unipotent 1 * Classification.quarterTurn).val = !![1,-1;1,0]
    rw [Matrix.SpecialLinearGroup.coe_mul]
    change !![(1 : ℝ),1;0,1] * !![0,-1;1,0] = _
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two]
  · change (semicircleFrame 0 1 zero_lt_one * Classification.quarterTurn).val = _
    rw [Matrix.SpecialLinearGroup.coe_mul]
    have hC : (semicircleFrame 0 1 zero_lt_one).val = !![(1 : ℝ)/2,-1;1/2,1] := by
      ext a b
      fin_cases a <;> fin_cases b <;> norm_num [semicircleFrame,endpointFrame]
    rw [hC]
    change !![(1 : ℝ)/2,-1;1/2,1] * !![0,-1;1,0] = !![-1,-(1/2);1,-(1/2)]
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two]

private theorem idealTrinion_reflection_val (i : Fin 3) :
    (reflectionLift (idealTrinionFrames i)).val =
      ![!![(-1 : ℝ),-2;0,1], !![1,-2;0,-1], !![0,1;1,0]] i := by
  unfold reflectionLift
  rw [← map_inv,Units.val_mul,Units.val_mul,Matrix.SpecialLinearGroup.mapGL_coe_matrix,
    Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  change (idealTrinionFrames i).val * !![(-1 : ℝ),0;0,1] *
    Matrix.adjugate (idealTrinionFrames i).val = _
  rw [idealTrinion_frame_val]
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [idealTrinionFrameMatrices,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]

private def idealTrinionEndMatrices : Fin 3 → SL(2, ℝ) :=
  ![⟨!![-1,4;0,-1],by norm_num [Matrix.det_fin_two]⟩,
    ⟨!![-2,-1;1,0],by norm_num [Matrix.det_fin_two]⟩,
    ⟨!![0,-1;1,-2],by norm_num [Matrix.det_fin_two]⟩]

/-- The actual ideal triangle deck is freely marked by its three literal
parabolic circuits, with the same prescribed end words as the mixed pants. -/
theorem idealTrinion_end_words :
    ∃ f : FreeGroup Bool ≃* idealTrinionDeck,
      ∀ i, |Matrix.trace (f (prescribedPantsEndWords i)).val.val| = 2 := by
  have h0 : Matrix.SpecialLinearGroup.mapGL ℝ (idealTrinionEndMatrices 0) =
      reflectionLift (idealTrinionFrames 0) * reflectionLift (idealTrinionFrames 1) := by
    apply Units.ext
    rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix,Units.val_mul,idealTrinion_reflection_val,
      idealTrinion_reflection_val]
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [idealTrinionEndMatrices,Matrix.mul_apply,Fin.sum_univ_two]
  have h1 : Matrix.SpecialLinearGroup.mapGL ℝ (idealTrinionEndMatrices 1) =
      reflectionLift (idealTrinionFrames 0) * reflectionLift (idealTrinionFrames 2) := by
    apply Units.ext
    rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix,Units.val_mul,idealTrinion_reflection_val,
      idealTrinion_reflection_val]
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [idealTrinionEndMatrices,Matrix.mul_apply,Fin.sum_univ_two]
  have h2 : Matrix.SpecialLinearGroup.mapGL ℝ (idealTrinionEndMatrices 2) =
      reflectionLift (idealTrinionFrames 2) * reflectionLift (idealTrinionFrames 1) := by
    apply Units.ext
    rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix,Units.val_mul,idealTrinion_reflection_val,
      idealTrinion_reflection_val]
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [idealTrinionEndMatrices,Matrix.mul_apply,Fin.sum_univ_two]
  obtain ⟨f,hf⟩ := prescribed_pants_marking_of_mirror_pairs idealTrinionFrames idealTrinionPoint
    idealTrinionPoint_positive idealTrinionFrames_disjoint idealTrinionEndMatrices h0 h1 h2
  let e := MulEquiv.subgroupCongr (show finiteReflectionChamberEvenGroup idealTrinionFrames
    idealTrinionPoint idealTrinionPoint_positive = idealTrinionDeck from rfl)
  refine ⟨f.trans e,fun i => ?_⟩
  change |Matrix.trace (f (prescribedPantsEndWords i)).val.val| = 2
  rw [hf]
  fin_cases i <;> norm_num [idealTrinionEndMatrices,Matrix.trace,Fin.sum_univ_two]

/-- The three literal marked primitive words exhaust the actual trinion
cusps and its geometric genus is zero. -/
theorem idealTrinion_marked_cusp_catalogue (hf : OrbitSurface.area idealTrinionDeck univ ≠ ⊤) :
    ∃ (f : FreeGroup Bool ≃* idealTrinionDeck) (e : Fin 3 ≃ ParabolicCuspClass idealTrinionDeck),
      (∀ i, ∃ p : primitiveParabolics idealTrinionDeck,
        p.val = f (prescribedPantsEndWords i) ∧ e i = Quotient.mk _ p) ∧
      geometricGenus idealTrinionDeck hf = 0 := by
  obtain ⟨f,hf'⟩ := idealTrinion_end_words
  let d (i : Fin 3) := f (prescribedPantsEndWords i)
  let p (i : Fin 3) : primitiveParabolics idealTrinionDeck :=
    ⟨d i,fun h => prescribedPantsEndWords_ne_one i (f.injective (h.trans (map_one f).symm)),hf' i,
      fun a m hm h => prescribedPantsEndWords_no_proper_power i (f.symm a) m hm (by
        change a ^ m = f (prescribedPantsEndWords i) at h
        simpa only [map_pow,f.symm_apply_apply] using congrArg f.symm h)⟩
  let q (i : Fin 3) : ParabolicCuspClass idealTrinionDeck := Quotient.mk _ (p i)
  have hq : Injective q := by
    intro i j h
    by_contra hij
    obtain ⟨b,hb|hb⟩ := (parabolicCuspClass_eq_iff idealTrinionDeck (p i) (p j)).mp h
    · apply prescribedPantsEndWords_distinct_unoriented i j hij (f.symm b)
      change f (prescribedPantsEndWords j) = b * f (prescribedPantsEndWords i) * b⁻¹ at hb
      exact Or.inl (by simpa only [map_mul,map_inv,f.symm_apply_apply] using (congrArg f.symm hb).symm)
    · apply prescribedPantsEndWords_distinct_unoriented i j hij (f.symm b)
      change f (prescribedPantsEndWords j) = b * (f (prescribedPantsEndWords i))⁻¹ * b⁻¹ at hb
      exact Or.inr (by simpa only [map_mul,map_inv,f.symm_apply_apply] using (congrArg f.symm hb).symm)
  let _ : Finite (ParabolicCuspClass idealTrinionDeck) := finite_parabolicCuspClass idealTrinionDeck hf
  have hN := Nat.card_le_card_of_injective q hq
  rw [Nat.card_fin] at hN
  change 3 ≤ cuspNumber idealTrinionDeck at hN
  have hNReal : (3 : ℝ) ≤ (cuspNumber idealTrinionDeck : ℝ) := by exact_mod_cast hN
  have hGB := (actual_area_genus_cusps idealTrinionDeck hf).symm.trans idealTrinionDeck_area
  have hh := congrArg ENNReal.toReal hGB
  have hNonneg : 0 ≤ 2 * Real.pi *
      (2 * (geometricGenus idealTrinionDeck hf : ℝ) - 2 + (cuspNumber idealTrinionDeck : ℝ)) := by
    apply mul_nonneg (by positivity)
    linarith only [hNReal,show 0 ≤ (geometricGenus idealTrinionDeck hf : ℝ) by positivity]
  rw [ENNReal.toReal_ofReal hNonneg,ENNReal.toReal_ofReal (by positivity)] at hh
  have hg := mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) (hh.trans (mul_one _).symm)
  have hng : (2 * geometricGenus idealTrinionDeck hf + cuspNumber idealTrinionDeck : ℕ) = 3 := by
    exact_mod_cast (show 2 * (geometricGenus idealTrinionDeck hf : ℝ) +
      (cuspNumber idealTrinionDeck : ℝ) = 3 by linarith)
  have hTotal : cuspNumber idealTrinionDeck = 3 := by omega
  have hGenus : geometricGenus idealTrinionDeck hf = 0 := by omega
  have hEq : Nat.card (Fin 3) = Nat.card (ParabolicCuspClass idealTrinionDeck) :=
    (Nat.card_fin 3).trans hTotal.symm
  let e := Equiv.ofBijective q ((Nat.bijective_iff_injective_and_card q).mpr ⟨hq,hEq⟩)
  exact ⟨f,e,fun i => ⟨p i,rfl,rfl⟩,hGenus⟩

end WP.V5.Local.BorderedSource
