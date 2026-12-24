import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.EndpointExactSpectralFactor
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MarkedPinchingClass
import Papers.WP.Proof.Spectral.CriticalMatching.FunnelSmoothFamily.NormalizedCuspFrames
import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassCuspUnitFrame
import Papers.WP.Proof.Geometry.ActualFilledNormal.NormalizedCuspLift

/-! The ordinary two generators and the marked pinched waist label every
actual primitive cusp of the literal zero-waist source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCollar
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FunnelSmoothFamily
open WP.V5.Spectral.FunnelCuffProof WP.V5.Spectral.PrimitiveBlocks
open WP.V5.Spectral.FunnelWordProof WP.V5.Spectral.ActualFilledNormal
open WP.V5.Spectral.FunnelWaistBorel
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FilledWeightCocycle
open scoped UpperHalfPlane MatrixGroups NNReal

namespace WP.V5.Spectral.SchulzeExact

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) := literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s

private def cuspGeneratorWord (i : Fin 3) : FreeGroup Bool :=
  ![FreeGroup.of true, FreeGroup.of false, markedUnitBlock true] i

private theorem cuspGeneratorWord_primitive (i : Fin 3) :
    cuspGeneratorWord i ≠ 1 ∧ NoPower (cuspGeneratorWord i) := by
  fin_cases i
  · exact free_A_primitive
  · exact free_B_primitive
  · change markedUnitBlock true ≠ 1 ∧ NoPower (markedUnitBlock true)
    simpa only [markedUnitBlock,ite_true,blockElement,zpow_one,NoPower] using free_AB_primitive

private theorem original_ordinary_generator_trace (s : ℝ≥0) (b : Bool) :
    Matrix.trace ((originalWordEquiv s (FreeGroup.of b) : sourceGroup s) : SL(2, ℝ)).val = 2 := by
  rw [originalWordEquiv_val,FunnelWaistBorel.wordMatrix]
  change Matrix.trace (sourceHom (2 * Real.cosh ((s : ℝ) / 4)) (FreeGroup.of b)).val = _
  simp only [sourceHom,FreeGroup.lift_apply_of]
  cases b <;> norm_num [sourceGenerator,parabolicA,parabolicB,Matrix.trace_fin_two]

private def sourcePrimitiveCuspFromWord (s : ℝ≥0) (i : Fin 3)
    (hTrace : |Matrix.trace
      ((originalWordEquiv s (cuspGeneratorWord i) : sourceGroup s) : SL(2, ℝ)).val| = 2) :
    primitiveParabolics (sourceGroup s) := by
  let e := originalWordEquiv s
  refine ⟨e (cuspGeneratorWord i),?_,hTrace,?_⟩
  · intro hn
    exact (cuspGeneratorWord_primitive i).1 (e.injective (hn.trans e.map_one.symm))
  · intro x n hn he
    apply (cuspGeneratorWord_primitive i).2 (e.symm x) n hn
    apply e.injective
    rw [map_pow,e.apply_symm_apply,he]

/-- The two original unpinched cusp primitive generators, in their
original marking for every waist including zero. -/
def originalOrdinaryCuspPrimitive (s : ℝ≥0) (i : Fin 2) :
    primitiveParabolics (sourceGroup s) :=
  sourcePrimitiveCuspFromWord s i.castSucc (by
    fin_cases i
    · change |Matrix.trace ((originalWordEquiv s (FreeGroup.of true) : sourceGroup s) :
        SL(2, ℝ)).val| = 2
      rw [original_ordinary_generator_trace,abs_of_pos (by norm_num)]
    · change |Matrix.trace ((originalWordEquiv s (FreeGroup.of false) : sourceGroup s) :
        SL(2, ℝ)).val| = 2
      rw [original_ordinary_generator_trace,abs_of_pos (by norm_num)])

/-- The literal third primitive parabolic at the pinched endpoint,
obtained from the original marked waist word. -/
def originalPinchedCuspPrimitive : primitiveParabolics (sourceGroup 0) :=
  sourcePrimitiveCuspFromWord 0 2 (by
    change |Matrix.trace ((originalWordEquiv 0 (markedUnitBlock true) : sourceGroup 0) :
      SL(2, ℝ)).val| = 2
    rw [originalWordEquiv_val,markedUnitBlock_trace]
    norm_num)

private theorem cuspGeneratorWord_exponents (i : Fin 3) :
    (((exponentSum true) (cuspGeneratorWord i)).toAdd,
      ((exponentSum false) (cuspGeneratorWord i)).toAdd) =
      ![((1 : ℤ), (0 : ℤ)), (0,1), (1,1)] i := by
  fin_cases i <;>
    norm_num [cuspGeneratorWord,markedUnitBlock,blockElement,exponentSum,
      FreeGroup.lift_apply_of,map_mul,toAdd_mul]

private theorem cuspGeneratorWord_distinct_up_to_inverse (i j : Fin 3)
    (b : FreeGroup Bool) (h : cuspGeneratorWord j = b * cuspGeneratorWord i * b⁻¹ ∨
      cuspGeneratorWord j = b * (cuspGeneratorWord i)⁻¹ * b⁻¹) : i = j := by
  have hE (u : Bool) (w : FreeGroup Bool) :
      ((exponentSum u) (b*w*b⁻¹)).toAdd = ((exponentSum u) w).toAdd := by
    simp only [map_mul,map_inv,toAdd_mul,toAdd_inv]
    ring
  let expPair (w : FreeGroup Bool) := (((exponentSum true) w).toAdd,((exponentSum false) w).toAdd)
  rcases h with h | h
  · have he := congrArg expPair h
    change expPair (cuspGeneratorWord j) = _ at he
    dsimp only [expPair] at he
    rw [hE,hE,cuspGeneratorWord_exponents,cuspGeneratorWord_exponents] at he
    fin_cases i <;> fin_cases j <;> norm_num at he <;> rfl
  · have he := congrArg expPair h
    dsimp only [expPair] at he
    rw [hE,hE] at he
    simp only [map_inv,toAdd_inv] at he
    have ei := cuspGeneratorWord_exponents i
    have ej := cuspGeneratorWord_exponents j
    have he' := ej.symm.trans (he.trans (congrArg (fun p : ℤ × ℤ => (-p.1,-p.2)) ei))
    fin_cases i <;> fin_cases j <;> norm_num at he'

private theorem source_card_labels_injective (s : ℝ≥0) {ι : Type*}
    (j : ι → Fin 3) (hj : Function.Injective j)
    (g : ι → primitiveParabolics (sourceGroup s))
    (hGen : ∀ p, (g p).val = originalWordEquiv s (cuspGeneratorWord (j p))) :
    Function.Injective (fun p => (Quotient.mk (parabolicCuspSetoid (sourceGroup s)) (g p) :
      ParabolicCuspClass (sourceGroup s))) := by
  intro p q he
  obtain ⟨b,hb | hb⟩ := (parabolicCuspClass_eq_iff (sourceGroup s) (g p) (g q)).mp he
  · apply hj
    apply cuspGeneratorWord_distinct_up_to_inverse (j p) (j q) ((originalWordEquiv s).symm b)
    left
    simpa only [hGen,map_mul,map_inv,MulEquiv.symm_apply_apply] using
      congrArg (originalWordEquiv s).symm hb
  · apply hj
    apply cuspGeneratorWord_distinct_up_to_inverse (j p) (j q) ((originalWordEquiv s).symm b)
    right
    simpa only [hGen,map_mul,map_inv,MulEquiv.symm_apply_apply] using
      congrArg (originalWordEquiv s).symm hb

/-- Both originally unpinched labelled cusps remain distinct on the
same actual surface. -/
theorem original_ordinary_cusp_labels_injective (s : ℝ≥0) :
    Function.Injective (fun i => (Quotient.mk (parabolicCuspSetoid (sourceGroup s))
      (originalOrdinaryCuspPrimitive s i) : ParabolicCuspClass (sourceGroup s))) :=
  source_card_labels_injective s Fin.castSucc (Fin.castSucc_injective 2)
    (originalOrdinaryCuspPrimitive s) (fun _ => rfl)

/-- The original source at zero has these three distinct primitive
cusp labels, exactly its two unpinched words and the marked waist. -/
def originalEndpointCuspPrimitive (i : Fin 3) : primitiveParabolics (sourceGroup 0) :=
  Fin.lastCases originalPinchedCuspPrimitive (originalOrdinaryCuspPrimitive 0) i

/-- At the original zero waist the primitive cusp catalogue has
exactly three entries, by the actual geometric Euler characteristic. -/
theorem original_zero_cusp_card :
    Nat.card (ParabolicCuspClass (sourceGroup 0)) = 3 := by
  let Γ := sourceGroup 0
  let : Finite (Quotient (parabolicCuspSetoid (sourceGroup 0))) :=
    finite_parabolicCuspClass Γ zero_waist_source_area_ne_top
  have hGen (i : Fin 3) :
      (originalEndpointCuspPrimitive i).val = originalWordEquiv 0 (cuspGeneratorWord i) := by
    fin_cases i <;> rfl
  have hi := source_card_labels_injective 0 id Function.injective_id
    originalEndpointCuspPrimitive hGen
  have hLow := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_fin] at hLow
  change 3 ≤ Nat.card (ParabolicCuspClass Γ) at hLow
  have hEuler := CompleteFiniteType.negativeEuler_eq Γ zero_waist_source_area_ne_top
  rw [zero_waist_source_negativeEuler] at hEuler
  change 1 + 2 = 2 * CompleteFiniteType.geometricGenus Γ zero_waist_source_area_ne_top +
    Nat.card (ParabolicCuspClass Γ) at hEuler
  change Nat.card (ParabolicCuspClass Γ) = 3
  refine le_antisymm ?_ hLow
  calc
    _ ≤ 2 * CompleteFiniteType.geometricGenus Γ zero_waist_source_area_ne_top +
      Nat.card (ParabolicCuspClass Γ) := Nat.le_add_left _ _
    _ = 3 := hEuler.symm

/-- No ordinary cusp outside the two native labels enters the
positive ordinary model, and no extra label appears at zero. -/
theorem original_zero_cusp_labels_bijective :
    Function.Bijective (fun i => (Quotient.mk (parabolicCuspSetoid (sourceGroup 0))
      (originalEndpointCuspPrimitive i) : ParabolicCuspClass (sourceGroup 0))) := by
  let : Finite (Quotient (parabolicCuspSetoid (sourceGroup 0))) :=
    finite_parabolicCuspClass (sourceGroup 0) zero_waist_source_area_ne_top
  have hGen (i : Fin 3) :
      (originalEndpointCuspPrimitive i).val = originalWordEquiv 0 (cuspGeneratorWord i) := by
    fin_cases i <;> rfl
  have hi := source_card_labels_injective 0 id Function.injective_id
    originalEndpointCuspPrimitive hGen
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨hi,?_⟩
  change Nat.card (Fin 3) = Nat.card (ParabolicCuspClass (sourceGroup 0))
  rw [original_zero_cusp_card,Nat.card_fin]

/-- A positive source with its true two cusp classes is labelled by
the same two ordinary marked generators that survive at zero. -/
theorem original_ordinary_cusp_labels_bijective (s : ℝ≥0)
    (hCard : Nat.card (ParabolicCuspClass (sourceGroup s)) = 2) :
    Function.Bijective (fun i => (Quotient.mk (parabolicCuspSetoid (sourceGroup s))
      (originalOrdinaryCuspPrimitive s i) : ParabolicCuspClass (sourceGroup s))) := by
  have hN : Nat.card (Quotient (parabolicCuspSetoid (sourceGroup s))) ≠ 0 := by
    change Nat.card (ParabolicCuspClass (sourceGroup s)) ≠ 0
    rw [hCard]
    norm_num
  let : Finite (Quotient (parabolicCuspSetoid (sourceGroup s))) := Nat.finite_of_card_ne_zero hN
  refine (Nat.bijective_iff_injective_and_card _).mpr
    ⟨original_ordinary_cusp_labels_injective s,?_⟩
  change Nat.card (Fin 2) = Nat.card (ParabolicCuspClass (sourceGroup s))
  rw [hCard,Nat.card_fin]

/-- The true ordinary cusp charts use the original smooth normalized
first and second frames throughout the waist family. -/
def originalOrdinaryCuspFrame (s : ℝ≥0) (i : Fin 2) : SL(2, ℝ) :=
  ![firstCuspFrame (2 * Real.cosh ((s : ℝ) / 4)),
    secondCuspFrame (2 * Real.cosh ((s : ℝ) / 4))] i

theorem original_ordinary_cusp_frame_period_one (s : ℝ≥0) (i : Fin 2) :
    inFrame (originalOrdinaryCuspFrame s i) (originalOrdinaryCuspPrimitive s i).val =
      unipotent 1 := by
  let w := 2 * Real.cosh ((s : ℝ) / 4)
  have hw : 0 < w := by positivity
  fin_cases i
  · change inFrame (firstCuspFrame w)
      ((originalWordEquiv s (FreeGroup.of true) : sourceGroup s) : SL(2, ℝ)) = _
    rw [originalWordEquiv_val,FunnelWaistBorel.wordMatrix]
    change inFrame (firstCuspFrame w) (sourceHom w (FreeGroup.of true)) = _
    simp only [sourceHom,FreeGroup.lift_apply_of,sourceGenerator,ite_true]
    exact firstCuspFrame_period_one w hw
  · change inFrame (secondCuspFrame w)
      ((originalWordEquiv s (FreeGroup.of false) : sourceGroup s) : SL(2, ℝ)) = _
    rw [originalWordEquiv_val,FunnelWaistBorel.wordMatrix]
    change inFrame (secondCuspFrame w) (sourceHom w (FreeGroup.of false)) = _
    simp only [sourceHom,FreeGroup.lift_apply_of,sourceGenerator,Bool.false_eq_true,ite_false]
    exact secondCuspFrame_period_one w hw

/-- The cutoff's selected class frame and the smoothly marked original
frame agree in physical height, with the ordinary signed angular phase
and a literal deck transition. -/
theorem original_ordinary_cusp_frame_class_readout (s : ℝ≥0) (i : Fin 2) :
    let Γ := sourceGroup s
    let a := originalOrdinaryCuspPrimitive s i
    let c : ParabolicCuspClass Γ := Quotient.mk (parabolicCuspSetoid Γ) a
    let P := originalOrdinaryCuspFrame s i
    ∃ (g : Γ) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      let Q := (g : SL(2, ℝ)) * classUnitFrame Γ c
      ∀ x : ℍ, (Q⁻¹ • x).im = (P⁻¹ • x).im ∧
        (Q⁻¹ • x).re = σ * (P⁻¹ • x).re + (Q⁻¹ • (P • UpperHalfPlane.I)).re := by
  intro Γ a c P
  obtain ⟨g,σ,hσ,hQ⟩ := group_parabolic_unit_frame Γ c a rfl
  let Q := (g : SL(2, ℝ)) * classUnitFrame Γ c
  let J := Q⁻¹ * P
  let E : ℍ ≃ᵢ ℍ :=
    ⟨(Homeomorph.smul J).toEquiv,isometry_smul ℍ J⟩
  have hE (x : ℍ) : E x = Q⁻¹ • (P • x) := by
    change (Q⁻¹ * P) • x = _
    exact mul_smul _ _ _
  have hP (x : ℍ) : a.val • (P • x) = P • ((1 : ℝ) +ᵥ x) := by
    change (a.val : SL(2, ℝ)) • (P • x) = _
    simpa only [zpow_one,Int.cast_one,one_mul] using framed_parabolic_zpow P a.val 1
      (Or.inl (original_ordinary_cusp_frame_period_one s i)) (1 : ℤ) x
  have hQ' (x : ℍ) : Q⁻¹ • (a.val • x) = σ +ᵥ (Q⁻¹ • x) := by
    have h := hQ (Q⁻¹ • x)
    change a.val • (Q • (Q⁻¹ • x)) = Q • (σ +ᵥ (Q⁻¹ • x)) at h
    rw [smul_inv_smul] at h
    rw [h,inv_smul_smul]
  have hT (x : ℍ) : E ((1 : ℝ) +ᵥ x) = σ +ᵥ E x := by
    rw [hE,hE,← hP,hQ']
  refine ⟨g,σ,hσ,fun x => ?_⟩
  have h := normal_cusp_lift_coordinates E 1 σ (Or.inl rfl) hσ hT (P⁻¹ • x)
  simp only [hE,smul_inv_smul,one_mul] at h
  exact h

end WP.V5.Spectral.SchulzeExact
