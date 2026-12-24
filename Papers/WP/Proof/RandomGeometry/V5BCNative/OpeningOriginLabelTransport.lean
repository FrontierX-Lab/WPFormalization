import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningOriginFoldWord
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningOriginLiftOrbit
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningPositiveFoldRepresentation
import Papers.WP.Proof.Spectral.Funnel.CuspClasses.SLParabolicCompatibility
import Papers.WP.Proof.Geometry.IdealEndpointNormalizer
import Papers.WP.Proof.Geometry.ActualIdealCycleParabolic
import Papers.WP.Proof.Local.CyclicTupleUnfolding.ParabolicIndex
import Papers.WP.Proof.Local.UniversalCyclicModels.MatrixNormal
import Papers.WP.Proof.Spectral.Funnel.PeripheralClasses.ConjugatePeripheralSystem

/-! The actual origin side cycle is the primitive distinguished old
cusp. It remains parabolic on the same positive fold representation. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

open Set
open scoped MatrixGroups UpperHalfPlane Classical

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common WP.V5.CuspOpening
open WP.V5.Spectral.ActualCuspCountProof WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCollar
open WP.V5.Stage1.CyclicUnfold WP.V5.Stage1.CyclicModels WP.V5.Spectral.MixedPeripheralProof

private theorem sl_low_left_conj_unipotent_one (B : SL(2,ℝ)) :
    (B*unipotent 1*B⁻¹) 1 0 = -(B 1 0)^2 := by
  change (B.val * (!![1,1;0,1] : Matrix (Fin 2) (Fin 2) ℝ) * (B⁻¹).val) 1 0 = _
  rw [idealFrame_inverse_val]
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    mul_one,mul_zero,add_zero]
  ring

private theorem sl_low_left_mul_zero {A B : SL(2,ℝ)} (hA : A 1 0 = 0) (hB : B 1 0 = 0) :
    (A*B) 1 0 = 0 := by
  change (A.val*B.val) 1 0 = 0
  simp [Matrix.mul_apply,Fin.sum_univ_two,hA,hB]

private theorem sl_low_left_inv_zero {A : SL(2,ℝ)} (hA : A 1 0 = 0) :
    A⁻¹ 1 0 = 0 := by
  rw [idealFrame_inverse_val]
  simp [hA]

private theorem conjugate_left_origin_fixed {A : SL(2,ℝ)} (h : A 0 1 = 0) :
    (oldOpeningOriginFrame*A*oldOpeningOriginFrame⁻¹) 1 0 = 0 := by
  have hInv : (oldOpeningOriginFrame⁻¹).val = !![0,1;-1,0] := by
    rw [idealFrame_inverse_val]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [oldOpeningOriginFrame]
  change ((!![0,-1;1,0] : Matrix (Fin 2) (Fin 2) ℝ)*A.val*(oldOpeningOriginFrame⁻¹).val) 1 0 = 0
  rw [hInv]
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  rw [h]
  norm_num

/-- The actual old normalized origin cusp chart, after one actual
deck move, fixes infinity in the left origin frame of the root tile. -/
theorem actual_old_origin_frame_fixes_infinity (t : StrictFiniteTree 0) (R : FiniteRealization t.val) :
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let a := R.cusps.atlas.scaling (R.cusps.labels i)
    ∃ γ : R.cusps.lift.group, (oldOpeningOriginFrame*(γ:SL(2,ℝ))*a) 1 0 = 0 := by
  intro i a
  let j := R.cusps.labels i
  let κ := R.cusps.atlas.generator j
  obtain ⟨γ,hPeriod⟩ := old_opening_origin_cusp_period_in_frame t R
  let A := oldOpeningOriginFrame*(γ:SL(2,ℝ))*a
  refine ⟨γ,?_⟩
  have hZero : (oldOpeningOriginFrame*((γ*κ*γ⁻¹ : R.cusps.lift.group):SL(2,ℝ))*
      oldOpeningOriginFrame⁻¹) 1 0 = 0 := by
    rcases hPeriod with h|h
    · rw [h]
      simp [unipotent]
    · rw [h]
      change -((unipotent (Real.sqrt 2 / finiteOriginScale t.val)⁻¹) 1 0) = 0
      exact neg_eq_zero.mpr rfl
  have hConj : A*(a⁻¹*(κ:SL(2,ℝ))*a)*A⁻¹ =
      oldOpeningOriginFrame*((γ*κ*γ⁻¹ : R.cusps.lift.group):SL(2,ℝ))*oldOpeningOriginFrame⁻¹ := by
    change A*(a⁻¹*(κ:SL(2,ℝ))*a)*A⁻¹ =
      oldOpeningOriginFrame*((γ:SL(2,ℝ))*(κ:SL(2,ℝ))*(γ:SL(2,ℝ))⁻¹)*oldOpeningOriginFrame⁻¹
    dsimp only [A]
    group
  rw [←hConj] at hZero
  have hK := WP.V5.Spectral.UniformCusps.generator_signed_frame R.cusps j
  change a⁻¹*(κ:SL(2,ℝ))*a = unipotent 1 ∨ a⁻¹*(κ:SL(2,ℝ))*a = -unipotent 1 at hK
  rcases hK with hK|hK
  · rw [hK,sl_low_left_conj_unipotent_one] at hZero
    exact sq_eq_zero_iff.mp (neg_eq_zero.mp hZero)
  · rw [hK,mul_neg,neg_mul] at hZero
    have h : -((A*unipotent 1*A⁻¹) 1 0) = 0 := hZero
    rw [sl_low_left_conj_unipotent_one,neg_neg] at h
    exact sq_eq_zero_iff.mp h

/-- The old origin stabilizer at the initial left ideal point is the
actual distinguished cusp, with primitive generator read from the old
atlas. In particular its identity is fixed before the opening. -/
theorem actual_old_left_origin_stabilizer (t : StrictFiniteTree 0) (R : FiniteRealization t.val) :
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let κ := R.cusps.atlas.generator (R.cusps.labels i)
    ∃ γ : R.cusps.lift.group, ∀ A : R.cusps.lift.group, (A : SL(2,ℝ)) 0 1 = 0 →
      ∃ m : ℤ, A = γ*κ^m*γ⁻¹ := by
  intro i κ
  let j := R.cusps.labels i
  let a := R.cusps.atlas.scaling j
  obtain ⟨γ,hFrame⟩ := actual_old_origin_frame_fixes_infinity t R
  let S := oldOpeningOriginFrame
  let B := S*(γ:SL(2,ℝ))*a
  have hb : B 1 0 = 0 := hFrame
  refine ⟨γ,?_⟩
  intro A hA
  let u := γ⁻¹*A*γ
  have hMiddle : (S*(A:SL(2,ℝ))*S⁻¹) 1 0 = 0 := conjugate_left_origin_fixed hA
  have hRight := sl_low_left_mul_zero (sl_low_left_mul_zero (sl_low_left_inv_zero hb) hMiddle) hb
  have hEq : B⁻¹*(S*(A:SL(2,ℝ))*S⁻¹)*B = a⁻¹*(u:SL(2,ℝ))*a := by
    change B⁻¹*(S*(A:SL(2,ℝ))*S⁻¹)*B =
      a⁻¹*((γ:SL(2,ℝ))⁻¹*(A:SL(2,ℝ))*(γ:SL(2,ℝ)))*a
    dsimp only [B]
    group
  rw [hEq] at hRight
  obtain ⟨m,hm⟩ := (R.cusps.atlas.stabilizer j u).mp hRight
  refine ⟨m,?_⟩
  calc
    A = γ*u*γ⁻¹ := by dsimp only [u]; group
    _ = _ := by rw [hm]

private theorem psl_parabolic_not_identity {a : PSL2} (h : IsParabolicPSL a) : a ≠ 1 := by
  obtain ⟨A,rfl,hA⟩ := h
  intro h
  obtain ⟨r,_,hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp
    ((QuotientGroup.eq_one_iff A).mp h)
  exact hA.1 ⟨r,hr⟩

private theorem psl_parabolic_inverse {a : PSL2} (h : IsParabolicPSL a) :
    IsParabolicPSL a⁻¹ := by
  obtain ⟨A,rfl,hA⟩ := h
  rw [←QuotientGroup.mk_inv]
  refine primitive_trace_two_parabolic ?_ A⁻¹ rfl ?_
  · rw [QuotientGroup.mk_inv]
    exact inv_ne_one.mpr (psl_parabolic_not_identity (isParabolicPSL_mk A hA))
  · rw [WP.Geometry.HyperbolicModel.Axial.Uniqueness.trace_inv]
    exact matrix_parabolic_trace A hA

private def oldOpeningWordEquiv {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (H : HolonomyRegularity D) : FreeGroup (OpeningFoldIndex t) ≃* Deck (actualGroup D H) :=
  (MonoidHom.ofInjective (openingFoldHom_injective D (show (0:ℝ) ≤ 0 from le_rfl))).trans
    (MulEquiv.subgroupCongr (openingFoldGroup_zero_eq_old_holonomy D))

private theorem openingDeckMarking_oldOpeningWordEquiv {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (H : HolonomyRegularity D) (d : ℝ) (hd : 0 ≤ d) (w : FreeGroup (OpeningFoldIndex t)) :
    (openingDeckMarking D (H:=H) d hd (oldOpeningWordEquiv D H w):PSL2) =
      openingFoldHom D d w := by
  change openingFoldHom D d ((oldOpeningWordEquiv D H).symm (oldOpeningWordEquiv D H w)) = _
  rw [MulEquiv.symm_apply_apply]

private theorem integer_exponent_abs_one {m k : ℤ} (h : m*k = 1) : m = 1 ∨ m = -1 := by
  have hAbs : m.natAbs*k.natAbs = 1 := by
    simpa only [Int.natAbs_mul,Int.natAbs_one] using congrArg Int.natAbs h
  have hm : m.natAbs=1 := Nat.dvd_one.mp ⟨k.natAbs,hAbs.symm⟩
  cases m with
  | ofNat n =>
    left
    change n = 1 at hm
    subst n
    rfl
  | negSucc n =>
    right
    have hN : n+1=1 := hm
    have hn : n=0 := by omega
    subst n
    rfl

private theorem actual_opening_origin_label_and_cycle_parabolic
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) (d : ℝ) (hd : 0 ≤ d) :
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    IsParabolicPSL ((openingFoldRepresentation R d hd).hom (R.cusps.peripheral.generator i)) ∧
      ∃ A : SL(2,ℝ), (QuotientGroup.mk A:PSL2) ∈ (openingFoldSurfaceGroup R.geometry.atlas d hd).val.group ∧
        IsParabolicPSL (QuotientGroup.mk A) ∧ A 0 1 = 0 := by
  intro i
  let D := R.geometry.atlas
  let H := R.geometry.holonomy
  let E := oldOpeningWordEquiv D H
  let b := R.cusps.peripheral.generator i
  let j := R.cusps.labels i
  let κ := R.cusps.atlas.generator j
  obtain ⟨w,Q,hExp,hEval,hFix,hTrace⟩ :=
    actual_origin_side_cycle_trace_fixed t.val D
  let g := E w
  let a := R.cusps.lift.equivalence.symm g
  have hProject : (QuotientGroup.mk (a:SL(2,ℝ)):PSL2) =
      QuotientGroup.mk (Q*openingMatrix 0) := by
    rw [R.cusps.lift.projects]
    change (R.cusps.lift.equivalence (R.cusps.lift.equivalence.symm g):PSL2) = _
    rw [MulEquiv.apply_symm_apply]
    exact hEval 0
  have hA : (a:SL(2,ℝ)) 0 1 = 0 := by
    rcases sl_mk_eq_sign _ _ hProject with h|h
    · rw [h]
      exact hFix 0
    · rw [h]
      exact neg_eq_zero.mpr (hFix 0)
  obtain ⟨γ,hStab⟩ := actual_old_left_origin_stabilizer t R
  obtain ⟨m,hm⟩ := hStab a hA
  let c := R.cusps.lift.equivalence γ
  have hK : R.cusps.lift.equivalence κ = b := by
    rw [WP.V5.Spectral.UniformCusps.generator_peripheral R.cusps j]
    simp only [j,b,Equiv.symm_apply_apply]
  have hG : g = c*b^m*c⁻¹ := by
    have hh := congrArg R.cusps.lift.equivalence hm
    change R.cusps.lift.equivalence a =
      R.cusps.lift.equivalence (γ*κ^m*γ⁻¹) at hh
    simpa only [a,MulEquiv.apply_symm_apply,map_mul,map_zpow,map_inv,hK,c] using hh
  let χ : Deck (actualGroup D H) →* Multiplicative ℤ :=
    (openingTargetExponent t.val).comp E.symm.toMonoidHom
  have hχ : Multiplicative.toAdd (χ g) = 1 := by
    simpa only [χ,g,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply] using hExp
  have hχ' : χ g = (χ b)^m := by
    rw [hG,map_mul,map_mul,map_zpow,map_inv,mul_comm (χ c),mul_assoc,mul_inv_cancel,mul_one]
  have hExp' : m*Multiplicative.toAdd (χ b) = 1 := by
    rw [hχ'] at hχ
    change m • Multiplicative.toAdd (χ b) = (1:ℤ) at hχ
    exact_mod_cast hχ
  have hM := integer_exponent_abs_one hExp'
  have hOld : IsParabolicPSL (g:PSL2) := by
    rcases hM with hm₁|hm₁
    · rw [hG,hm₁,zpow_one]
      exact parabolic_conjugate (c:PSL2) _ (R.cusps.peripheral.parabolic i)
    · rw [hG,hm₁,zpow_neg_one]
      exact parabolic_conjugate (c:PSL2) _
        (psl_parabolic_inverse (R.cusps.peripheral.parabolic i))
  have hOldM : IsParabolicPSL (QuotientGroup.mk (Q*openingMatrix 0)) := (hEval 0) ▸ hOld
  have hTr := matrix_parabolic_trace _ ((isParabolicPSL_mk_iff _).mp hOldM)
  let e := openingDeckMarking D (H:=H) d hd
  have hNew : (e g:PSL2) = (QuotientGroup.mk (Q*openingMatrix d):PSL2) :=
    (openingDeckMarking_oldOpeningWordEquiv D H d hd w).trans (hEval d)
  have hNon : (QuotientGroup.mk (Q*openingMatrix d):PSL2) ≠ 1 := by
    intro h
    have hh : openingFoldHom D d w = openingFoldHom D d 1 := by rw [hEval,h,map_one]
    have hw : w=1 := openingFoldHom_injective D hd hh
    rw [hw,map_one] at hExp
    exact (zero_ne_one : (0:ℤ) ≠ 1) hExp
  have hNewPar : IsParabolicPSL (e g:PSL2) := by
    rw [hNew]
    exact primitive_trace_two_parabolic hNon _ rfl (by rwa [hTrace d])
  have hMap := congrArg (fun x : Deck (actualGroup D H) => (e x:PSL2)) hG
  simp only [map_mul,map_zpow,map_inv,Subgroup.coe_mul,Subgroup.coe_zpow,Subgroup.coe_inv] at hMap
  let k : PSL2 := e c
  have hAux : IsParabolicPSL (k⁻¹*(e g:PSL2)*k) := by
    simpa only [inv_inv] using parabolic_conjugate k⁻¹ _ hNewPar
  refine ⟨?_,⟨Q*openingMatrix d,?_,hNew ▸ hNewPar,hFix d⟩⟩
  · change IsParabolicPSL (e b:PSL2)
    rcases hM with hm₁|hm₁
    · have he : (e b:PSL2) = k⁻¹*(e g:PSL2)*k := by
        rw [hMap,hm₁,zpow_one]
        dsimp only [k]
        group
      exact he.symm ▸ hAux
    · have he : (e b:PSL2) = (k⁻¹*(e g:PSL2)*k)⁻¹ := by
        rw [hMap,hm₁,zpow_neg_one]
        dsimp only [k]
        group
      exact he.symm ▸ psl_parabolic_inverse hAux
  · change (QuotientGroup.mk (Q*openingMatrix d):PSL2) ∈ (openingFoldHom D d).range
    exact ⟨w,hEval d⟩

/-- The actual original distinguished origin label remains parabolic
in the same degree-one opening. -/
theorem actual_opening_origin_label_parabolic (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (d : ℝ) (hd : 0 ≤ d) :
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    IsParabolicPSL ((openingFoldRepresentation R d hd).hom (R.cusps.peripheral.generator i)) :=
  (actual_opening_origin_label_and_cycle_parabolic t R d hd).1

/-- The actual new origin cycle has a parabolic lift fixing the
distinguished left ideal point at the real coordinate zero. -/
theorem actual_opening_origin_parabolic_at_zero (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (d : ℝ) (hd : 0 ≤ d) :
    ∃ A : SL(2,ℝ), (QuotientGroup.mk A:PSL2) ∈ (openingFoldSurfaceGroup R.geometry.atlas d hd).val.group ∧
      IsParabolicPSL (QuotientGroup.mk A) ∧ A 0 1 = 0 :=
  (actual_opening_origin_label_and_cycle_parabolic t R d hd).2


private theorem sl_upper_right_mul_zero {A B : SL(2,ℝ)} (hA : A 0 1 = 0) (hB : B 0 1 = 0) :
    (A*B) 0 1 = 0 := by
  change (A.val*B.val) 0 1 = 0
  simp [Matrix.mul_apply,Fin.sum_univ_two,hA,hB]

private theorem sl_upper_right_inv_zero {A : SL(2,ℝ)} (hA : A 0 1 = 0) :
    A⁻¹ 0 1 = 0 := by
  rw [idealFrame_inverse_val]
  simp [hA]

private theorem horizontal_translation_inv (x : ℝ) : (unipotent x)⁻¹ = unipotent (-x) := by
  apply Subtype.ext
  rw [idealFrame_inverse_val]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [unipotent]

/-- The two ideal ends of a developed old vertical side are actual
parabolic ends of the same positive quotient. The upper end uses the
unchanged leaf generator. The lower end uses exactly the conjugate of
the positive origin cycle by the actual partial side word. -/
theorem actual_opening_non_target_vertical_side_parabolic_ends
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) (d : ℝ) (hd : 0 ≤ d)
    (p : List Bool) (hp : ValidAddress (.inl t.val) p)
    (hLeaf : IsLeaf (.inl t.val) (addressVertex (.inl t.val) p hp)) :
    let H := (openingFoldSurfaceGroup R.geometry.atlas d hd).val.group
    let v := addressVertex (.inl t.val) p hp
    ∃ B : SL(2,ℝ), (QuotientGroup.mk B:PSL2) = R.geometry.atlas.chart v ∧
      (QuotientGroup.mk (B*unipotent 1*B⁻¹):PSL2) ∈ H ∧
      ∀ j : Fin 2, ∃ C : SL(2,ℝ), C 0 1 = 0 ∧ IsParabolicPSL (QuotientGroup.mk C) ∧
        (QuotientGroup.mk ((B*unipotent (j.val:ℝ))*C*(B*unipotent (j.val:ℝ))⁻¹):PSL2) ∈ H := by
  let D := R.geometry.atlas
  let H := (openingFoldSurfaceGroup D d hd).val.group
  let v := addressVertex (.inl t.val) p hp
  let g : OpeningFoldIndex t.val := ⟨v,hLeaf⟩
  obtain ⟨B,hB,hEnds⟩ := actual_opening_non_target_leaf_endpoints_in_origin_orbit t.val D p hp
  obtain ⟨P,hP,hPar,hFix⟩ := actual_opening_origin_parabolic_at_zero t R d hd
  refine ⟨B,hB,?_,?_⟩
  · have hFold : (QuotientGroup.mk (B*unipotent 1*B⁻¹):PSL2) = openingFoldHom D d (FreeGroup.of g) := by
      rw [QuotientGroup.mk_mul,QuotientGroup.mk_mul,QuotientGroup.mk_inv,hB]
      simp only [openingFoldHom,FreeGroup.lift_apply_of,openingFoldGenerator,foldGenerator]
      rfl
    change (QuotientGroup.mk (B*unipotent 1*B⁻¹):PSL2) ∈ (openingFoldHom D d).range
    exact ⟨FreeGroup.of g,hFold.symm⟩
  · intro j
    obtain ⟨w,A,hW,a,ha,hA⟩ := hEnds j
    let x : ℝ := j.val
    let J := B*unipotent x
    let M := J⁻¹*A
    have hX : (B⁻¹*A) 0 1 = a*x := by
      have h := congrFun hA 0
      simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two,x] using h
    have hY : (B⁻¹*A) 1 1 = a := by
      have h := congrFun hA 1
      simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two,x] using h
    have hM : M 0 1 = 0 := by
      have he : M = unipotent (-x)*(B⁻¹*A) := by
        simp only [M,J,mul_inv_rev,horizontal_translation_inv,mul_assoc]
      rw [he]
      change ((!![1,-x;0,1] : Matrix (Fin 2) (Fin 2) ℝ)*(B⁻¹*A).val) 0 1 = 0
      simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,Matrix.cons_val_zero,
        Matrix.cons_val_one,Matrix.cons_val_fin_one,one_mul]
      rw [hX,hY]
      ring
    let C := M*P*M⁻¹
    have hC : C 0 1 = 0 := sl_upper_right_mul_zero (sl_upper_right_mul_zero hM hFix)
      (sl_upper_right_inv_zero hM)
    have hCP : IsParabolicPSL (QuotientGroup.mk C) := by
      rw [show C = M*P*M⁻¹ from rfl,QuotientGroup.mk_mul,QuotientGroup.mk_mul,QuotientGroup.mk_inv]
      exact parabolic_conjugate _ _ hPar
    refine ⟨C,hC,hCP,?_⟩
    have hEx : J*C*J⁻¹ = A*P*A⁻¹ := by
      dsimp only [C,M]
      group
    have hAg : (QuotientGroup.mk A:PSL2) ∈ H := by
      change (QuotientGroup.mk A:PSL2) ∈ (openingFoldHom D d).range
      exact ⟨w,(hW d).symm⟩
    change (QuotientGroup.mk (J*C*J⁻¹):PSL2) ∈ H
    rw [hEx,QuotientGroup.mk_mul,QuotientGroup.mk_mul,QuotientGroup.mk_inv]
    exact H.mul_mem (H.mul_mem hAg hP) (H.inv_mem hAg)

/-- Every actual original label except the opened target is still a
parabolic element in the very same canonical positive representation. -/
theorem actual_opening_retained_label_parabolic (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (d : ℝ) (hd : 0 ≤ d) (i : Fin (t.val.1.numLeaves+2)) (hi : i ≠ 0) :
    IsParabolicPSL ((openingFoldRepresentation R d hd).hom (R.cusps.peripheral.generator i)) := by
  by_cases hj : i.val < t.val.1.numLeaves+1
  · let j : Fin (t.val.1.numLeaves+1) := ⟨i.val,hj⟩
    apply actual_opening_retained_leaf_label_parabolic R d hd j
    intro h
    apply hi
    apply Fin.ext
    change j.val = 0
    exact congrArg (fun k : Fin (t.val.1.numLeaves+1) => k.val) h
  · have he : i = ⟨t.val.1.numLeaves+1,by omega⟩ := by
      apply Fin.ext
      change i.val = t.val.1.numLeaves+1
      have hBound := i.isLt
      omega
    rw [he]
    exact actual_opening_origin_label_parabolic t R d hd

private theorem psl_parabolic_zpow_of_ne_one {a : PSL2} (h : IsParabolicPSL a) (m : ℤ)
    (hm : a^m ≠ 1) : IsParabolicPSL (a^m) := by
  obtain ⟨A,rfl,hA⟩ := h
  obtain ⟨P,q,hForm⟩ := exists_signed_unipotent_frame A (matrix_parabolic_trace A hA)
  have hq : q ≠ 0 := by
    intro hZero
    have hFrame : projectSL (inFrame P A) = 1 := by
      rw [hZero,unipotent_zero] at hForm
      rcases hForm with h|h
      · rw [h,map_one]
      · rw [h,projectSL_neg,map_one]
    change projectSL (P⁻¹*A*P) = 1 at hFrame
    rw [map_mul,map_mul,map_inv] at hFrame
    have hIdentity : (QuotientGroup.mk A:PSL2) = 1 := by
      change projectSL A = 1
      calc
        projectSL A = projectSL P * ((projectSL P)⁻¹ * projectSL A * projectSL P) *
          (projectSL P)⁻¹ := by group
        _ = 1 := by rw [hFrame]; group
    exact hm (by rw [hIdentity,one_zpow])
  apply primitive_trace_two_parabolic hm (A^m)
  · exact map_zpow projectSL A m
  · exact abs_trace_zpow_of_signed_frame P A q hq hForm m

/-- The labelled zero-length orbit condition now implies actual
parabolicity in the fixed positive image for every old deck element.
This proves one whole direction of the cusp field in the mixed slice. -/
theorem actual_opening_parabolic_of_retained_orbit (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (d : ℝ) (hd : 0 ≤ d) (b : Deck (openingOldReference R).val)
    (h : ∃ (i : Fin (t.val.1.numLeaves+2)) (a : Deck (openingOldReference R).val) (m : ℤ),
      i ≠ 0 ∧ m ≠ 0 ∧ b = a * (R.cusps.peripheral.generator i)^m * a⁻¹) :
    IsParabolicPSL ((openingFoldRepresentation R d hd).hom b) := by
  obtain ⟨i,a,m,hi,hm,rfl⟩ := h
  let e := openingDeckMarking R.geometry.atlas (H:=R.geometry.holonomy) d hd
  let g := R.cusps.peripheral.generator i
  have hg : IsParabolicPSL (e g:PSL2) := actual_opening_retained_label_parabolic t R d hd i hi
  have hn : (e g:PSL2)^m ≠ 1 := by
    intro h
    have hPow : (e g)^m = 1 := Subtype.ext h
    have hG : g^m = 1 := e.injective (by simpa only [map_zpow,map_one] using hPow)
    have hOrder := (isOfFinOrder_iff_zpow_eq_one).mpr ⟨m,hm,hG⟩
    obtain ⟨n,hn,hOne⟩ := hOrder.exists_pow_eq_one
    exact (R.cusps.peripheral.primitive i).1
      ((openingOldReference R).val.property.2 g n hn hOne)
  change IsParabolicPSL (e (a*g^m*a⁻¹):PSL2)
  simp only [map_mul,map_zpow,map_inv,Subgroup.coe_mul,Subgroup.coe_zpow,Subgroup.coe_inv]
  exact parabolic_conjugate (e a:PSL2) _ (psl_parabolic_zpow_of_ne_one hg m hn)

end WP.V5.Brownian.BC.OpeningHead
