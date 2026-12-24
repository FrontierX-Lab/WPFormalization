import Papers.WP.Proof.Spectral.EisensteinConstantTerm.InitialUniform
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OneOrbitIntegral
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OrdinaryRightCosets

/-! The constant Fourier term is the original diagonal wave plus the
original width-one scattering matrix times the outgoing wave. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ) (i j : Fin C.count)

local notation "Λ" => CuspCosets Γ C j
local notation "Q" => OrdinaryCuspCoset Γ C i j
local notation "D" => OrdinaryCuspDoubleCoset Γ C i j
local notation "G" => ordinaryCuspCosetPeriodEquiv Γ C i j
local notation "A" d:max => cuspFrameBetween Γ C i j (d).out.val.out

/-- The ordinary constant contribution at height one, grouped into genuine
actual double cosets of the two prescribed peripheral subgroups. -/
def initialCuspDoubleCosetContribution (s : ℂ) : ℂ :=
  ∑' d : D, ((((A d) 1 0)^2 : ℝ) : ℂ)^(-s) * (∫ t, eisensteinRealLineKernel s t)

private def termIntegral (s : ℂ) (y : {y : ℝ // 0 < y}) (q : Λ) : ℂ :=
  ∫ x : ℝ in Icc (0 : ℝ) 1, initialEisensteinTerm Γ C j s (C.scaling i • Cusps.upperPoint x y) q

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem termIntegral_diagonal (s : ℂ) (y : {y : ℝ // 0 < y})
    (q : Λ) (h : IsDiagonalCuspCoset Γ C i j q) :
    termIntegral Γ C i j s y q = (y.val : ℂ)^s := by
  obtain ⟨rfl,rfl⟩ := h
  have hTerm (x : ℝ) :
      initialEisensteinTerm Γ C i s (C.scaling i • Cusps.upperPoint x y) (leftPeripheralCoset Γ C i 1) =
        (y.val : ℂ)^s := by
    rw [initial_eisenstein_term_of_left_peripheral_representative Γ C i]
    simp only [Subgroup.coe_one,one_smul,inv_smul_smul]
    simp [Cusps.upperPoint]
  simp only [termIntegral,hTerm,integral_const]
  have hVol : (volume : Measure ℝ) (Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  change (((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) univ).toReal • (y.val : ℂ)^s = _
  rw [Measure.restrict_apply_univ,hVol,ENNReal.toReal_one,one_smul]

private theorem termIntegral_right_period (s : ℂ) (y : {y : ℝ // 0 < y})
    (d : D) (m : ℤ) :
    termIntegral Γ C i j s y ((G (d,m)).val) =
      (∫ x : ℝ in Icc (0 : ℝ) 1, (((A d) • Cusps.upperPoint (x+m) y).im : ℂ)^s) := by
  let r : Γ := d.out.val.out
  unfold termIntegral
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  rw [ordinaryCuspCosetPeriodEquiv_apply]
  change initialEisensteinTerm Γ C j s (C.scaling i • Cusps.upperPoint x y)
      (leftPeripheralCoset Γ C j (r*(C.generator i)^m)) =
        (((A d) • Cusps.upperPoint (x+m) y).im : ℂ)^s
  rw [initial_eisenstein_term_of_left_peripheral_representative Γ C j]
  change (((C.scaling j)⁻¹ •
        (((r : SL(2,ℝ))*(C.generator i : SL(2,ℝ))^m) •
          (C.scaling i • Cusps.upperPoint x y))).im : ℂ)^s = _
  rw [mul_smul,original_cusp_generator_zpow_moves_period Γ C i]
  simp only [cuspFrameBetween,mul_smul,r]

private theorem termIntegral_ordinary_sum (s : ℂ) (hs : 1 < s.re)
    (y : {y : ℝ // 0 < y}) (h : Summable (termIntegral Γ C i j s y)) :
    (∑' q : Q, termIntegral Γ C i j s y q.val) =
      (y.val : ℂ)^(1-s) * initialCuspDoubleCosetContribution Γ C i j s := by
  have hO := h.subtype (fun q => ¬ IsDiagonalCuspCoset Γ C i j q)
  have hS : Summable (fun p : D × ℤ => termIntegral Γ C i j s y ((G p).val)) :=
    ((G).summable_iff).mpr hO
  rw [←(G).tsum_eq (fun q : Q => termIntegral Γ C i j s y q.val),hS.tsum_prod]
  calc
    _ = ∑' d : D, ((((A d) 1 0)^2 : ℝ) : ℂ)^(-s) * (y.val : ℂ)^(1-s) *
        ∫ t, eisensteinRealLineKernel s t := by
      congr 1
      funext d
      simp_rw [termIntegral_right_period Γ C i j s y d]
      exact (horocycle_free_orbit_integral (A d)
        ((cusp_coset_lower_left_nonzero_iff Γ C i j d.out.val).mpr d.out.property) s hs y).tsum_eq
    _ = _ := by
      unfold initialCuspDoubleCosetContribution
      rw [←tsum_mul_left]
      congr 1
      funext d
      ring

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem termIntegral_diagonal_sum (s : ℂ) (y : {y : ℝ // 0 < y}) :
    (∑' q : {q : Λ // IsDiagonalCuspCoset Γ C i j q}, termIntegral Γ C i j s y q.val) =
      if i = j then (y.val : ℂ)^s else 0 := by
  classical
  by_cases h : i = j
  · let q₀ : {q : Λ // IsDiagonalCuspCoset Γ C i j q} := ⟨leftPeripheralCoset Γ C j 1,h,rfl⟩
    have hSingle (q : {q : Λ // IsDiagonalCuspCoset Γ C i j q}) (hq : q ≠ q₀) :
        termIntegral Γ C i j s y q.val = 0 :=
      (hq (Subtype.ext q.property.2)).elim
    rw [tsum_eq_single q₀ hSingle,ite_eq_left h]
    exact termIntegral_diagonal Γ C i j s y q₀.val q₀.property
  · let : IsEmpty {q : Λ // IsDiagonalCuspCoset Γ C i j q} := ⟨fun q => h q.property.1⟩
    simp [h]

variable (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)

/-- The exact native double-coset expansion for the original width-one
constant term in its initial right half-plane. -/
theorem initial_eisenstein_constant_double_coset_expansion_of_initial
    (hE : InitialEisensteinIdentification Γ C E)
    (s : ℂ) (hs : 1 < s.re) (y : {y : ℝ // 0 < y}) :
    (∫ x : ℝ in Icc (0 : ℝ) 1, E j s (Cusps.horocyclePoint Γ (C.scaling i) x y)) =
      (if i = j then (y.val : ℂ)^s else 0) +
        (y.val : ℂ)^(1-s) * initialCuspDoubleCosetContribution Γ C i j s := by
  let T := termIntegral Γ C i j s y
  have hSum := initial_eisenstein_horocycle_integral_hasSum_of_initial Γ C E hE i j s hs y
  have hS : Summable T := hSum.summable
  have hEq : (∫ x : ℝ in Icc (0 : ℝ) 1, E j s (Cusps.horocyclePoint Γ (C.scaling i) x y)) =
      ∑' q, T q := hSum.tsum_eq.symm
  rw [hEq,←hS.tsum_subtype_add_tsum_subtype_compl {q : Λ | IsDiagonalCuspCoset Γ C i j q}]
  exact congrArg₂ (·+·) (termIntegral_diagonal_sum Γ C i j s y)
    (termIntegral_ordinary_sum Γ C i j s hs y hS)

theorem initial_eisenstein_constant_double_coset_expansion
    (hE : EisensteinIdentification Γ C E)
    (s : ℂ) (hs : 1 < s.re) (y : {y : ℝ // 0 < y}) :
    (∫ x : ℝ in Icc (0 : ℝ) 1, E j s (Cusps.horocyclePoint Γ (C.scaling i) x y)) =
      (if i = j then (y.val : ℂ)^s else 0) +
        (y.val : ℂ)^(1-s) * initialCuspDoubleCosetContribution Γ C i j s :=
  initial_eisenstein_constant_double_coset_expansion_of_initial Γ C i j E hE.1 s hs y

/-- The outgoing wave uses the exact scattering matrix already defined
on the same actual atlas and same Eisenstein functions. -/
theorem initial_eisenstein_constant_term_of_initial
    (hE : InitialEisensteinIdentification Γ C E)
    (s : ℂ) (hs : 1 < s.re) (y : {y : ℝ // 0 < y}) :
    (∫ x : ℝ in Icc (0 : ℝ) 1, E j s (Cusps.horocyclePoint Γ (C.scaling i) x y)) =
      (if i = j then (y.val : ℂ)^s else 0) +
        (y.val : ℂ)^(1-s) * scatteringMatrix Γ C E s i j := by
  have hOne := initial_eisenstein_constant_double_coset_expansion_of_initial Γ C i j E hE s hs
    ⟨1,zero_lt_one⟩
  have hA : scatteringMatrix Γ C E s i j = initialCuspDoubleCosetContribution Γ C i j s := by
    unfold scatteringMatrix
    rw [hOne]
    simp only [Complex.ofReal_one,Complex.one_cpow,one_mul]
    split_ifs <;> ring
  rw [hA]
  exact initial_eisenstein_constant_double_coset_expansion_of_initial Γ C i j E hE s hs y

theorem initial_eisenstein_constant_term
    (hE : EisensteinIdentification Γ C E)
    (s : ℂ) (hs : 1 < s.re) (y : {y : ℝ // 0 < y}) :
    (∫ x : ℝ in Icc (0 : ℝ) 1, E j s (Cusps.horocyclePoint Γ (C.scaling i) x y)) =
      (if i = j then (y.val : ℂ)^s else 0) +
        (y.val : ℂ)^(1-s) * scatteringMatrix Γ C E s i j :=
  initial_eisenstein_constant_term_of_initial Γ C i j E hE.1 s hs y

#print axioms initial_eisenstein_constant_double_coset_expansion
#print axioms initial_eisenstein_constant_term

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
