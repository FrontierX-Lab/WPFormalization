import Papers.WP.Proof.Spectral.EisensteinConstantTerm.InitialConstantTerm

/-! Inverting original double cosets exchanges the exact two cusp labels
and preserves the squared lower-left entry in their genuine width-one frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Stage1.RegularizedHeat.CuspAtlasCount WP.V5.Spectral.FunnelPingPongProof

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ) (i j : Fin C.count)

local notation "F" => cuspFrameBetween Γ C i j
local notation "Q" => OrdinaryCuspCoset Γ C i j
local notation "D" => OrdinaryCuspDoubleCoset Γ C i j

private theorem frame_inv (d : Γ) :
    cuspFrameBetween Γ C j i d⁻¹ = (F d)⁻¹ := by
  simp only [cuspFrameBetween,Subgroup.coe_inv,mul_inv_rev,inv_inv,mul_assoc]

private theorem frame_inv_lower_left (d : Γ) :
    cuspFrameBetween Γ C j i d⁻¹ 1 0 = -(F d 1 0) := by
  rw [frame_inv]
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  rfl

private theorem frame_mul_period (d : Γ) (m n : ℤ) :
    F ((C.generator j)^m*d*(C.generator i)^n) =
      inFrame (C.scaling j) ((C.generator j : SL(2,ℝ))^m) *
        F d * inFrame (C.scaling i) ((C.generator i : SL(2,ℝ))^n) := by
  simp only [cuspFrameBetween,inFrame,Subgroup.coe_mul,Subgroup.coe_zpow]
  group

private theorem frame_period_lower_left_square (d : Γ) (m n : ℤ) :
    (F ((C.generator j)^m*d*(C.generator i)^n) 1 0)^2 = (F d 1 0)^2 := by
  rw [frame_mul_period]
  have hp (k : Fin C.count) (r : ℤ) :
      inFrame (C.scaling k) ((C.generator k : SL(2,ℝ))^r) = unipotent (r:ℝ) ∨
      inFrame (C.scaling k) ((C.generator k : SL(2,ℝ))^r) = -unipotent (r:ℝ) := by
    simpa only [mul_one] using signed_inFrame_zpow_in_cusp_frame (C.scaling k)
      (C.generator k : SL(2,ℝ)) 1 one_ne_zero (generator_inFrame Γ C k) r
  rcases hp j m with hM | hM <;> rcases hp i n with hN | hN <;>
    rw [hM,hN] <;>
    simp [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_neg,Matrix.mul_apply,Matrix.vecMul,
      dotProduct,Fin.sum_univ_two,unipotent]

private def ordinaryMk (d : Γ) (hd : F d 1 0 ≠ 0) : Q :=
  ⟨leftPeripheralCoset Γ C j d, by
    rintro ⟨hij,he⟩
    apply hd
    apply (cusp_frame_lower_left_zero_iff Γ C i j d).mpr
    refine ⟨hij,?_⟩
    obtain ⟨m,hm⟩ := (leftPeripheralCoset_eq_iff Γ C j d 1).mp he
    exact ⟨m,by simpa using hm.symm⟩⟩

private def doubleMk (d : Γ) (hd : F d 1 0 ≠ 0) : D :=
  Quotient.mk _ (ordinaryMk Γ C i j d hd)

private theorem double_mk_eq_iff (d f : Γ) (hd : F d 1 0 ≠ 0) (hf : F f 1 0 ≠ 0) :
    doubleMk Γ C i j d hd = doubleMk Γ C i j f hf ↔
      ∃ m n : ℤ, d = (C.generator j)^m*f*(C.generator i)^n := by
  unfold doubleMk
  rw [Quotient.eq]
  change (∃ n : ℤ, ordinaryRightPeriod Γ C i j (ordinaryMk Γ C i j f hf) n =
      ordinaryMk Γ C i j d hd) ↔ _
  constructor
  · rintro ⟨n,hn⟩
    have h := congrArg Subtype.val hn
    change leftPeripheralRightMultiply Γ C i j (leftPeripheralCoset Γ C j f) n =
      leftPeripheralCoset Γ C j d at h
    rw [leftPeripheralRightMultiply_mk] at h
    obtain ⟨m,hm⟩ := (leftPeripheralCoset_eq_iff Γ C j d _).mp h.symm
    exact ⟨m,n,by simpa only [mul_assoc] using hm⟩
  · rintro ⟨m,n,hm⟩
    refine ⟨n,Subtype.ext ?_⟩
    change leftPeripheralRightMultiply Γ C i j (leftPeripheralCoset Γ C j f) n =
      leftPeripheralCoset Γ C j d
    rw [leftPeripheralRightMultiply_mk]
    exact ((leftPeripheralCoset_eq_iff Γ C j d _).mpr ⟨m,by simpa only [mul_assoc] using hm⟩).symm

private theorem double_mk_out (δ : D) :
    doubleMk Γ C i j δ.out.val.out ((cusp_coset_lower_left_nonzero_iff Γ C i j _).mpr δ.out.property) = δ := by
  unfold doubleMk
  rw [show ordinaryMk Γ C i j δ.out.val.out _ = δ.out from Subtype.ext (Quotient.out_eq _)]
  exact Quotient.out_eq δ

private def inverse_double (δ : D) : OrdinaryCuspDoubleCoset Γ C j i :=
  doubleMk Γ C j i δ.out.val.out⁻¹ (by
    rw [frame_inv_lower_left]
    exact neg_ne_zero.mpr ((cusp_coset_lower_left_nonzero_iff Γ C i j _).mpr δ.out.property))

private theorem inverse_double_of_mk (d : Γ) (hd : F d 1 0 ≠ 0) :
    inverse_double Γ C i j (doubleMk Γ C i j d hd) =
      doubleMk Γ C j i d⁻¹ (by rw [frame_inv_lower_left]; exact neg_ne_zero.mpr hd) := by
  let δ := doubleMk Γ C i j d hd
  have hEq : doubleMk Γ C i j δ.out.val.out
      ((cusp_coset_lower_left_nonzero_iff Γ C i j _).mpr δ.out.property) = doubleMk Γ C i j d hd :=
    double_mk_out Γ C i j δ
  obtain ⟨m,n,h⟩ := (double_mk_eq_iff Γ C i j _ _ _ _).mp hEq
  unfold inverse_double
  apply (double_mk_eq_iff Γ C j i _ _ _ _).mpr
  refine ⟨-n,-m,?_⟩
  rw [show (doubleMk Γ C i j d hd).out.val.out = δ.out.val.out from rfl,h]
  simp only [mul_inv_rev,zpow_neg,mul_assoc]

/-- Inversion exchanges the two literal peripheral double-coset quotients. -/
def originalOrdinaryDoubleCosetSwap : D ≃ OrdinaryCuspDoubleCoset Γ C j i where
  toFun := inverse_double Γ C i j
  invFun := inverse_double Γ C j i
  left_inv δ := by
    change inverse_double Γ C j i (doubleMk Γ C j i δ.out.val.out⁻¹ (by
      rw [frame_inv_lower_left]
      exact neg_ne_zero.mpr ((cusp_coset_lower_left_nonzero_iff Γ C i j _).mpr δ.out.property))) = δ
    rw [inverse_double_of_mk]
    simpa only [inv_inv] using double_mk_out Γ C i j δ
  right_inv δ := by
    change inverse_double Γ C i j (doubleMk Γ C i j δ.out.val.out⁻¹ (by
      rw [frame_inv_lower_left]
      exact neg_ne_zero.mpr ((cusp_coset_lower_left_nonzero_iff Γ C j i _).mpr δ.out.property))) = δ
    rw [inverse_double_of_mk]
    simpa only [inv_inv] using double_mk_out Γ C j i δ

private theorem inverse_double_square (δ : D) :
    (cuspFrameBetween Γ C j i ((originalOrdinaryDoubleCosetSwap Γ C i j δ).out.val.out) 1 0)^2 =
      (F δ.out.val.out 1 0)^2 := by
  let f := δ.out.val.out
  let γ := originalOrdinaryDoubleCosetSwap Γ C i j δ
  have hf : cuspFrameBetween Γ C j i f⁻¹ 1 0 ≠ 0 := by
    rw [frame_inv_lower_left]
    exact neg_ne_zero.mpr ((cusp_coset_lower_left_nonzero_iff Γ C i j _).mpr δ.out.property)
  have hEq : doubleMk Γ C j i γ.out.val.out
      ((cusp_coset_lower_left_nonzero_iff Γ C j i _).mpr γ.out.property) =
      doubleMk Γ C j i f⁻¹ hf := double_mk_out Γ C j i γ
  obtain ⟨m,n,h⟩ := (double_mk_eq_iff Γ C j i _ _ _ _).mp hEq
  change (cuspFrameBetween Γ C j i γ.out.val.out 1 0)^2 = (F f 1 0)^2
  rw [h,frame_period_lower_left_square,frame_inv_lower_left,neg_sq]

/-- The original double-coset expansion is symmetric in its incoming and
outgoing cusp labels, using their exact native normalized coordinates. -/
theorem initial_cusp_double_coset_contribution_symmetric (s : ℂ) :
    initialCuspDoubleCosetContribution Γ C i j s = initialCuspDoubleCosetContribution Γ C j i s := by
  unfold initialCuspDoubleCosetContribution
  rw [←(originalOrdinaryDoubleCosetSwap Γ C i j).tsum_eq]
  congr 1
  funext δ
  rw [inverse_double_square]

/-- The same original width-one scattering matrix is symmetric at every
initial point where its literal coset series is absolutely convergent. -/
theorem original_initial_scattering_symmetric_of_initial
    (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ) (hE : InitialEisensteinIdentification Γ C E)
    (s : ℂ) (hs : 1<s.re) :
    scatteringMatrix Γ C E s i j = scatteringMatrix Γ C E s j i := by
  have he (k l : Fin C.count) :
      scatteringMatrix Γ C E s k l = initialCuspDoubleCosetContribution Γ C k l s := by
    unfold scatteringMatrix
    rw [initial_eisenstein_constant_double_coset_expansion_of_initial Γ C k l E hE s hs ⟨1,zero_lt_one⟩]
    simp only [Complex.ofReal_one,Complex.one_cpow,one_mul]
    split_ifs <;> ring
  rw [he i j,he j i]
  exact initial_cusp_double_coset_contribution_symmetric Γ C i j s

theorem original_initial_scattering_symmetric
    (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ) (hE : EisensteinIdentification Γ C E)
    (s : ℂ) (hs : 1<s.re) :
    scatteringMatrix Γ C E s i j = scatteringMatrix Γ C E s j i :=
  original_initial_scattering_symmetric_of_initial Γ C i j E hE.1 s hs

#print axioms originalOrdinaryDoubleCosetSwap
#print axioms original_initial_scattering_symmetric

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
