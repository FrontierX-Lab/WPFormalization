import Papers.WP.Proof.Spectral.RegularizedVariationComponents.CuspAtlasCount
import Papers.WP.Proof.Spectral.RegularizedHeatSource.SelbergSourceProposal
import Papers.WP.Proof.Geometry.ParabolicPowerFrame
import Papers.WP.Proof.Spectral.Funnel.PingPong.ParabolicComplexAction

/-! The canonical left peripheral cosets are partitioned by the actual
right period action. Away from a shared ideal end each orbit is free. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Stage1.RegularizedHeat.CuspAtlasCount WP.V5.Spectral.FunnelPingPongProof

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

/-- The literal original two cusp frames around a matrix in the ambient deck group. -/
def cuspFrameBetween (i j : Fin C.count) (d : Γ) : SL(2,ℝ) :=
  (C.scaling j)⁻¹ * (d : SL(2,ℝ)) * C.scaling i

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem signed_cusp_generator_power (i : Fin C.count) (m : ℤ) :
    inFrame (C.scaling i) ((C.generator i : SL(2,ℝ))^m) = unipotent (m : ℝ) ∨
      inFrame (C.scaling i) ((C.generator i : SL(2,ℝ))^m) = -unipotent (m : ℝ) := by
  simpa only [mul_one] using signed_inFrame_zpow_in_cusp_frame (C.scaling i)
    (C.generator i : SL(2,ℝ)) 1 one_ne_zero (generator_inFrame Γ C i) m

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The signed original generator moves any point of its actual width-one
frame by the exact integer horocycle period. -/
theorem original_cusp_generator_zpow_moves_period
    (i : Fin C.count) (m : ℤ) (x : ℝ) (y : {y : ℝ // 0 < y}) :
    ((C.generator i : SL(2,ℝ))^m) • (C.scaling i • Cusps.upperPoint x y) =
      C.scaling i • Cusps.upperPoint (x + m) y := by
  let P := C.scaling i
  let A := (C.generator i : SL(2,ℝ))^m
  have hAP : A*P = P*inFrame P A := by unfold inFrame; group
  change A • (P • Cusps.upperPoint x y) = P • Cusps.upperPoint (x + m) y
  rw [←mul_smul,hAP,mul_smul]
  congr 1
  have hForm := signed_cusp_generator_power Γ C i m
  have hAct :
      inFrame P A • Cusps.upperPoint x y = parabolicA (m : ℝ) • Cusps.upperPoint x y := by
    rcases hForm with h | h
    · rw [h]
      rfl
    · rw [h,WP.Geometry.HyperbolicModel.Axial.neg_smul]
      rfl
  rw [hAct]
  apply UpperHalfPlane.ext
  rw [parabolicA_coe_smul]
  change ((x : ℂ) + (y.val : ℂ)*Complex.I) + ((m : ℝ) : ℂ) =
    ((x + (m : ℝ) : ℝ) : ℂ) + (y.val : ℂ)*Complex.I
  push_cast
  ring

/-- The canonical quotient map for the original left peripheral cosets. -/
def leftPeripheralCoset (j : Fin C.count) (d : Γ) : CuspCosets Γ C j :=
  Quotient.mk _ d

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Equality of original left peripheral cosets is a literal left power
of the prescribed period generator on a representative. -/
theorem leftPeripheralCoset_eq_iff (j : Fin C.count) (d f : Γ) :
    leftPeripheralCoset Γ C j d = leftPeripheralCoset Γ C j f ↔
      ∃ m : ℤ, d = (C.generator j)^m * f := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := Quotient.exact h
    obtain ⟨m,hm⟩ := a.property
    exact ⟨m,ha.symm.trans (congrArg (fun b : Γ => b*f) hm.symm)⟩
  · rintro ⟨m,rfl⟩
    apply Quotient.sound
    exact ⟨⟨(C.generator j)^m,⟨m,rfl⟩⟩,rfl⟩

/-- Right multiplication descends on the actual left peripheral quotient. -/
def leftPeripheralRightMultiply (i j : Fin C.count) (q : CuspCosets Γ C j) (m : ℤ) :
    CuspCosets Γ C j :=
  leftPeripheralCoset Γ C j (q.out * (C.generator i)^m)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The right period action is computed by the original matrix product
on any representative of the same left peripheral coset. -/
theorem leftPeripheralRightMultiply_mk (i j : Fin C.count) (d : Γ) (m : ℤ) :
    leftPeripheralRightMultiply Γ C i j (leftPeripheralCoset Γ C j d) m =
      leftPeripheralCoset Γ C j (d * (C.generator i)^m) := by
  have h : leftPeripheralCoset Γ C j (leftPeripheralCoset Γ C j d).out =
      leftPeripheralCoset Γ C j d := Quotient.out_eq _
  obtain ⟨n,hn⟩ := (leftPeripheralCoset_eq_iff Γ C j _ _).mp h
  apply (leftPeripheralCoset_eq_iff Γ C j _ _).mpr
  exact ⟨n,(congrArg (fun a : Γ => a*(C.generator i)^m) hn).trans (mul_assoc _ _ _)⟩

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Right period zero is the identity on the actual cosets. -/
theorem leftPeripheralRightMultiply_zero (i j : Fin C.count) (q : CuspCosets Γ C j) :
    leftPeripheralRightMultiply Γ C i j q 0 = q := by
  unfold leftPeripheralRightMultiply
  rw [zpow_zero,mul_one]
  exact Quotient.out_eq q

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Successive original right periods add on the actual quotient. -/
theorem leftPeripheralRightMultiply_add (i j : Fin C.count)
    (q : CuspCosets Γ C j) (m n : ℤ) :
    leftPeripheralRightMultiply Γ C i j (leftPeripheralRightMultiply Γ C i j q m) n =
      leftPeripheralRightMultiply Γ C i j q (m+n) := by
  refine Quotient.inductionOn q ?_
  intro d
  change leftPeripheralRightMultiply Γ C i j (leftPeripheralRightMultiply Γ C i j
      (leftPeripheralCoset Γ C j d) m) n =
    leftPeripheralRightMultiply Γ C i j (leftPeripheralCoset Γ C j d) (m+n)
  rw [leftPeripheralRightMultiply_mk,leftPeripheralRightMultiply_mk,leftPeripheralRightMultiply_mk,
    zpow_add,mul_assoc]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Multiplication on the left by an original peripheral period fixes the
height in the actual output cusp frame. -/
theorem original_left_period_fixes_framed_height (j : Fin C.count) (m : ℤ) (z : ℍ) :
    ((C.scaling j)⁻¹ • ((C.generator j : SL(2,ℝ))^m • z)).im =
      ((C.scaling j)⁻¹ • z).im := by
  let P := C.scaling j
  let A := (C.generator j : SL(2,ℝ))^m
  have h := signed_unipotent_action (inFrame P A) (m : ℝ)
    (signed_cusp_generator_power Γ C j m) (P⁻¹ • z)
  have hEq : inFrame P A • (P⁻¹ • z) = P⁻¹ • (A • z) := by
    unfold inFrame
    simp only [mul_smul,smul_inv_smul]
  rw [hEq] at h
  change (P⁻¹ • (A • z)).im = (P⁻¹ • z).im
  rw [h]
  exact UpperHalfPlane.vadd_im _ _

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Every physical term of the Eisenstein sum can use an arbitrary
representative of its original left peripheral coset. -/
theorem initial_eisenstein_term_of_left_peripheral_representative
    (j : Fin C.count) (s : ℂ) (z : ℍ) (d : Γ) :
    initialEisensteinTerm Γ C j s z (leftPeripheralCoset Γ C j d) =
      ((((C.scaling j)⁻¹ • ((d : SL(2,ℝ)) • z)).im : ℝ) : ℂ)^s := by
  obtain ⟨m,hm⟩ := (leftPeripheralCoset_eq_iff Γ C j _ _).mp
    (Quotient.out_eq (leftPeripheralCoset Γ C j d))
  change ((((C.scaling j)⁻¹ • (((leftPeripheralCoset Γ C j d).out : Γ) : SL(2,ℝ)) • z).im : ℝ) : ℂ)^s = _
  rw [hm]
  change (((C.scaling j)⁻¹ • (((C.generator j : SL(2,ℝ))^m * (d : SL(2,ℝ))) • z)).im : ℂ)^s = _
  rw [mul_smul,original_left_period_fixes_framed_height Γ C j m ((d : SL(2,ℝ)) • z)]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem framed_period_right_eq_left (i j : Fin C.count) (d : Γ) (m n : ℤ)
    (h : d * (C.generator i)^m = (C.generator j)^n * d) :
    cuspFrameBetween Γ C i j d * inFrame (C.scaling i) ((C.generator i : SL(2,ℝ))^m) =
      inFrame (C.scaling j) ((C.generator j : SL(2,ℝ))^n) * cuspFrameBetween Γ C i j d := by
  have hMat : (d : SL(2,ℝ)) * (C.generator i : SL(2,ℝ))^m =
      (C.generator j : SL(2,ℝ))^n * (d : SL(2,ℝ)) := congrArg Subtype.val h
  unfold cuspFrameBetween inFrame
  calc
    _ = (C.scaling j)⁻¹ * ((d : SL(2,ℝ)) * (C.generator i : SL(2,ℝ))^m) * C.scaling i := by group
    _ = (C.scaling j)⁻¹ * ((C.generator j : SL(2,ℝ))^n * (d : SL(2,ℝ))) * C.scaling i := by rw [hMat]
    _ = _ := by group

private theorem nonzero_lower_left_of_signed_period_equation
    (A : SL(2,ℝ)) (m n : ℤ) (B D : SL(2,ℝ))
    (hb : B = unipotent (m : ℝ) ∨ B = -unipotent (m : ℝ))
    (hd : D = unipotent (n : ℝ) ∨ D = -unipotent (n : ℝ))
    (hA : A 1 0 ≠ 0) (h : A*B = D*A) : m = 0 := by
  have h₀ := congrArg (fun z : SL(2,ℝ) => z 1 0) h
  have h₁ := congrArg (fun z : SL(2,ℝ) => z 1 1) h
  rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;>
    simp [Matrix.SpecialLinearGroup.coe_mul,unipotent,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] at h₀ h₁
  · exact h₁.resolve_left hA
  · exact (hA (by linarith)).elim
  · exact (hA (by linarith)).elim
  · exact h₁.resolve_left hA

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- In distinct ideal directions no nontrivial right period preserves an
actual left coset. The proof uses the two actual coherent SL signs. -/
theorem leftPeripheralRightMultiply_eq_self_implies_zero
    (i j : Fin C.count) (q : CuspCosets Γ C j) (m : ℤ)
    (h : cuspFrameBetween Γ C i j q.out 1 0 ≠ 0)
    (hEq : leftPeripheralRightMultiply Γ C i j q m = q) : m = 0 := by
  have hq : leftPeripheralCoset Γ C j q.out = q := Quotient.out_eq q
  have hEq' : leftPeripheralCoset Γ C j (q.out*(C.generator i)^m) =
      leftPeripheralCoset Γ C j q.out := hEq.trans hq.symm
  obtain ⟨n,hn⟩ := (leftPeripheralCoset_eq_iff Γ C j _ _).mp hEq'
  exact nonzero_lower_left_of_signed_period_equation (cuspFrameBetween Γ C i j q.out) m n _ _
    (signed_cusp_generator_power Γ C i m) (signed_cusp_generator_power Γ C j n) h
    (framed_period_right_eq_left Γ C i j q.out m n hn)

#print axioms original_cusp_generator_zpow_moves_period
#print axioms leftPeripheralCoset_eq_iff
#print axioms leftPeripheralRightMultiply_eq_self_implies_zero

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
