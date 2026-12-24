import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningForwardCriterion
import Papers.WP.Proof.Local.UniversalCyclicModels.MatrixNormal
import Papers.WP.Proof.Local.CyclicTupleUnfolding.ParabolicIndex
import Papers.WP.Proof.Local.CyclicTupleUnfolding.PrimitiveGroup
import Papers.WP.Proof.Geometry.UnipotentCentralizer

/-! On the mixed labelled sphere, a stabilizing pure re-marking admits
a finite-order lift fixing a genuine parabolic generator. We also show
that the oriented physical image determines the opened moduli point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups
open Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Stage1.CyclicModels WP.V5.Stage1.CyclicUnfold
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry

namespace WP.V5.CuspOpening

private theorem opening_psl_shift_centralizer (s : ℝ) (hs : s ≠ 0) (u : PSL2)
    (hu : Commute (projectSL (unipotent s)) u) :
    ∃ t : ℝ, u = projectSL (unipotent t) := by
  obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective u
  have he : projectSL (A * unipotent s * A⁻¹) = projectSL (unipotent s) := by
    change Commute _ (projectSL A) at hu
    rw [map_mul,map_mul,map_inv,← hu.eq,mul_inv_cancel_right]
  have h : Commute (unipotent s) A := by
    rcases sl2_eq_or_eq_neg_of_projective_eq _ _ he with e | e
    · change unipotent s * A = A * unipotent s
      exact (congrArg (fun X : SL(2, ℝ) => X * A) e).trans (by group)
    · have hl : Matrix.trace (unipotent s).val = 2 := by norm_num [unipotent,Matrix.trace_fin_two]
      have hh := hl
      rw [e,Matrix.SpecialLinearGroup.coe_neg,Matrix.trace_neg,trace_conjugate] at hh
      linarith
  obtain ⟨t,ht⟩ := WP.Geometry.HyperbolicCusps.signed_unipotent_of_commute s hs A h
  refine ⟨t,?_⟩
  change projectSL A = _
  rcases ht with e | e
  · rw [e]
  · rw [e,projectSL_neg]

private theorem opening_shift_add (r s : ℝ) : projectSL (unipotent (r+s)) =
    projectSL (unipotent r) * projectSL (unipotent s) := by
  rw [← map_mul]
  apply congrArg projectSL
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unipotent,Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_apply,Fin.sum_univ_two,add_comm]

private theorem opening_shift_pow (r : ℝ) (n : ℕ) :
    projectSL (unipotent r) ^ n = projectSL (unipotent (n * r)) := by
  induction n with
  | zero =>
    have h : unipotent 0 = (1 : SL(2, ℝ)) := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [unipotent]
    rw [Nat.cast_zero,zero_mul,h,map_one,pow_zero]
  | succ n ih =>
    rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,opening_shift_add]

/-- No extra centralizer appears by taking a positive power of a
transformation in the centralizer of a genuine parabolic element. -/
theorem opening_commute_of_parabolic_power {p u b : PSL2} (hp : IsParabolicPSL p)
    (hp' : p ≠ 1) (hu : Commute p u) {m : ℕ} (hm : 0 < m) (hb : Commute (u ^ m) b) :
    Commute u b := by
  obtain ⟨A,ha,hA⟩ := hp
  obtain ⟨g,hg⟩ := parabolic_normal_form p hp' ⟨A,ha,matrix_parabolic_abs_trace A hA⟩
  let C := MulAut.conj g
  have hU : Commute (projectSL (unipotent 1)) (C u) := by
    have h := hu.map C
    change Commute (g * p * g⁻¹) (C u) at h
    rcases hg with e | e
    · rwa [e] at h
    · rwa [e,Commute.inv_left_iff] at h
  obtain ⟨t,ht⟩ := opening_psl_shift_centralizer 1 one_ne_zero _ hU
  have hb' := hb.map C
  rw [map_pow,ht,opening_shift_pow] at hb'
  apply C.injective
  rw [map_mul,map_mul,ht]
  by_cases ht0 : t = 0
  · have h0 := opening_shift_pow 0 0
    rw [pow_zero,Nat.cast_zero,zero_mul] at h0
    rw [ht0,← h0,one_mul,mul_one]
  obtain ⟨r,hr⟩ := opening_psl_shift_centralizer (m * t)
    (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') ht0) _ hb'
  rw [hr,← opening_shift_add,← opening_shift_add,add_comm]

private theorem opening_inner_power_trivial {Γ : SurfaceGroup}
    (p q : Deck Γ) (hp : IsPrimitiveDeck Γ p) (hq : IsPrimitiveDeck Γ q)
    (χ : Deck Γ →* Multiplicative ℤ) (hχp : (χ p).toAdd = 1) (hχq : χ q = 1)
    (B : MulAut (Deck Γ)) (hFix : B p = p) (hinv : ∀ a, χ (B a) = χ a)
    (w : Deck Γ) (hw : χ w = 1) (hBW : B q = w * q * w⁻¹)
    (m : ℕ) (k : Deck Γ) (hM : B ^ m = MulAut.conj k) :
    B ^ m = 1 := by
  have hp' (n : ℕ) : (B ^ n) p = p := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',MulAut.mul_apply,ih,hFix]
  have hq' (n : ℕ) : ∃ v : Deck Γ, χ v = 1 ∧ (B ^ n) q = v * q * v⁻¹ := by
    induction n with
    | zero => exact ⟨1,map_one χ,by simp⟩
    | succ n ih =>
      obtain ⟨v,hv,hv'⟩ := ih
      refine ⟨B v * w,by rw [map_mul,hinv,hv,hw,one_mul],?_⟩
      rw [pow_succ',MulAut.mul_apply,hv',map_mul,map_mul,map_inv,hBW]
      group
  have hkp : Commute p k := by
    have h := hp' m
    rw [hM,MulAut.conj_apply] at h
    exact ((eq_mul_inv_iff_mul_eq).mp h.symm)
  obtain ⟨v,hv,hv'⟩ := hq' m
  rw [hM,MulAut.conj_apply] at hv'
  have hkq : Commute q (v⁻¹ * k) := by
    change q * (v⁻¹ * k) = v⁻¹ * k * q
    calc
      _ = v⁻¹ * (v * q * v⁻¹) * k := by group
      _ = _ := by rw [← hv']; group
  obtain ⟨r,hr⟩ := Subgroup.mem_zpowers_iff.mp (primitive_centralizer_mem Γ p hp k hkp)
  obtain ⟨s,hs⟩ := Subgroup.mem_zpowers_iff.mp (primitive_centralizer_mem Γ q hq _ hkq)
  have h0 : χ k = 1 := by
    have h := congrArg χ hs
    rw [map_zpow,hχq,one_zpow,map_mul,map_inv,hv,inv_one,one_mul] at h
    exact h.symm
  rw [← hr,map_zpow] at h0
  have h1 := congrArg Multiplicative.toAdd h0
  rw [Int.toAdd_zpow,hχp,one_mul,toAdd_one] at h1
  rw [hM,← hr,h1,zpow_zero,map_one]

private theorem opening_action_power {Γ : SurfaceGroup} (B : MulAut (Deck Γ))
    (ρ : Deck Γ →* PSL2) (u : PSL2) (hU : ∀ b, ρ (B b) = u * ρ b * u⁻¹)
    (m : ℕ) (b : Deck Γ) : ρ ((B ^ m) b) = u ^ m * ρ b * (u ^ m)⁻¹ := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',MulAut.mul_apply,hU,ih,pow_succ']
    group

/-- Normalize the two peripheral conjugates by an inner change. The
second conjugator is chosen with zero first peripheral exponent. -/
private theorem opening_normalized_peripheral_lift {Γ : SurfaceGroup}
    (p q : Deck Γ) (χ : Deck Γ →* Multiplicative ℤ) (hχp : (χ p).toAdd = 1)
    (A : MulAut (Deck Γ)) (hp : ∃ u, A p = u * p * u⁻¹) (hq : ∃ v, A q = v * q * v⁻¹) :
    ∃ c w : Deck Γ, c * A p * c⁻¹ = p ∧ χ w = 1 ∧ c * A q * c⁻¹ = w * q * w⁻¹ := by
  obtain ⟨u,hu⟩ := hp
  obtain ⟨v,hv⟩ := hq
  let n := -(χ (u⁻¹ * v)).toAdd
  let c := p ^ n * u⁻¹
  refine ⟨c,c * v,?_,?_,?_⟩
  · rw [hu]
    calc
      _ = p ^ n * p * (p ^ n)⁻¹ := by unfold c; group
      _ = p := by rw [((Commute.refl p).zpow_left n).eq,mul_inv_cancel_right]
  · apply Multiplicative.toAdd.injective
    unfold c
    rw [mul_assoc,map_mul,map_zpow,toAdd_mul,Int.toAdd_zpow,hχp,one_mul,toAdd_one]
    exact neg_add_cancel _
  · rw [hv]
    group

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
  {L : Fin n → ℝ} {M : WPSource.GeometricMarkingGroup P}

set_option maxHeartbeats 1100000 in
-- The proof simultaneously uses the pure automorphism subgroup and its inner quotient.
/-- The labelled stabilizer has no nonidentity finite-order element if
one puncture has a primitive exponent annihilating another peripheral. -/
theorem opening_pure_fixed_element
    (C : BorderedWP.InversePrecompositionAction P L M)
    (ρ : BorderedWP.MarkedRepresentation P L) (i j : Fin n) (hi : L i = 0)
    (χ : Deck R.val →* Multiplicative ℤ)
    (hχi : (χ (P.generator i)).toAdd = 1) (hχj : χ (P.generator j) = 1)
    (hinv : ∀ A : M.geometricAut, ∀ b, χ (A.val b) = χ b)
    (a : WPSource.MappingClass P M) (ha : IsOfFinOrder a)
    (hf : BorderedWP.move P L C a (BorderedWP.toMarkedClass ρ) =
      BorderedWP.toMarkedClass ρ) : a = 1 := by
  let : M.inner.Normal := M.inner_normal
  let π := WPSource.mappingClassOf P M
  have hSurj : Function.Surjective π := QuotientGroup.mk'_surjective M.inner
  obtain ⟨A,rfl⟩ := hSurj a
  let p := P.generator i
  let q := P.generator j
  let σ : BorderedWP.MarkedRepresentation P L :=
    ⟨BorderedWP.precompose P L A ρ,C.admissible A ρ⟩
  have hFixed : BorderedWP.toMarkedClass σ = BorderedWP.toMarkedClass ρ :=
    (C.on_representatives A ρ).symm.trans hf
  obtain ⟨u,hu⟩ := WP.V5.BoundaryRelabelProposal.actual_mixed_marked_conjugate_of_class_eq
    σ ρ hFixed
  have hU (d : Deck R.val) : ρ.val.hom ((A⁻¹).val d) = u * ρ.val.hom d * u⁻¹ := by
    rw [hu d]
    change _ = u * (u⁻¹ * ρ.val.hom ((A⁻¹).val d) * u) * u⁻¹
    group
  have hLabels := ((M.geometric_mem (A⁻¹).val).mp (A⁻¹).property).1
  obtain ⟨c,w,hp,hw,hq⟩ := opening_normalized_peripheral_lift p q χ hχi
    (A⁻¹).val (hLabels i) (hLabels j)
  let K : M.geometricAut := ⟨MulAut.conj c,M.all_inner c⟩
  let B := K * A⁻¹
  have hK : π K = 1 := (QuotientGroup.eq_one_iff K).mpr ((M.inner_mem K).mpr ⟨c,rfl⟩)
  have hB : π B = (π A)⁻¹ := by rw [show B = K * A⁻¹ from rfl,map_mul,map_inv,hK,one_mul]
  obtain ⟨m,hm,hm'⟩ := isOfFinOrder_iff_pow_eq_one.mp ha
  have hM : π (B ^ m) = 1 := by rw [map_pow,hB,inv_pow,hm',inv_one]
  obtain ⟨k,hk⟩ := (M.inner_mem _).mp ((QuotientGroup.eq_one_iff _).mp hM)
  have hPer : B.val ^ m = 1 :=
    opening_inner_power_trivial p q (P.primitive i) (P.primitive j) χ hχi hχj
      B.val hp (hinv B) w hw hq m k hk
  let U := ρ.val.hom c * u
  have hAct (d : Deck R.val) : ρ.val.hom (B.val d) = U * ρ.val.hom d * U⁻¹ := by
    change ρ.val.hom (c * (A⁻¹).val d * c⁻¹) = _
    rw [map_mul,map_mul,map_inv,hU]
    unfold U
    group
  have hCp : Commute (ρ.val.hom p) U := by
    have h := hAct p
    rw [show B.val p = p from hp] at h
    exact eq_mul_inv_iff_mul_eq.mp h
  have hPar : IsParabolicPSL (ρ.val.hom p) :=
    (ρ.property.cusps p).mpr ⟨i,1,1,hi,one_ne_zero,by simp [p]⟩
  have hne : ρ.val.hom p ≠ 1 := fun h => (P.primitive i).1
    (ρ.property.faithful (h.trans (map_one ρ.val.hom).symm))
  have hOne : B = 1 := by
    apply Subtype.ext
    apply MulEquiv.ext
    intro d
    have h := opening_action_power B.val ρ.val.hom U hAct m d
    rw [hPer,MulAut.one_apply] at h
    have hCd : Commute (U ^ m) (ρ.val.hom d) := (eq_mul_inv_iff_mul_eq.mp h).symm
    have he := opening_commute_of_parabolic_power hPar hne hCp hm hCd
    apply ρ.property.faithful
    change ρ.val.hom (B.val d) = ρ.val.hom d
    rw [hAct,he.eq,mul_inv_cancel_right]
  rw [hOne,map_one] at hB
  exact inv_eq_one.mp hB.symm

open WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.FiniteForestGeometry
open WP.V5.Brownian.BC.OpeningHead

private theorem opening_mixed_stabilizer_order {g : ℕ}
    {D : ReferencePants R P g} {F : BorderedWP.ClassicalFNCoordinates D L}
    {C : BorderedWP.InversePrecompositionAction P L M}
    {μ : MeasureTheory.Measure (BorderedWP.Moduli P L)}
    (O : BorderedWP.OrbifoldMeasureCharts P F M C μ)
    (x : BorderedWP.MarkedClass P L) (b : WPSource.MappingClass P M)
    (hb : BorderedWP.move P L C b x = x) : IsOfFinOrder b := by
  let _ := C.action
  have hCover : BorderedWP.forgetMarking P L x ∈
      ⋃ i, BorderedWP.forgetMarking P L '' O.domain i := by
    rw [O.cover]
    exact mem_univ _
  obtain ⟨i,y,hy,hxy⟩ := mem_iUnion.mp hCover
  obtain ⟨a,ha⟩ := (C.orbit_fibres y x).mp hxy
  change a • y = x at ha
  change b • x = x at hb
  let K := BorderedWP.actualStabilizer P L C (O.centre i)
  have hK : a⁻¹ * b * a ∈ K := by
    by_contra hne
    apply disjoint_left.mp (O.separated i _ hne) _ hy
    refine ⟨y,hy,?_⟩
    change (a⁻¹ * b * a) • y = y
    rw [mul_smul,mul_smul,ha,hb,← ha,inv_smul_smul]
  let _ := O.stabilizer_finite i
  have h := K.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨a⁻¹ * b * a,hK⟩ : K))
  change IsOfFinOrder (a⁻¹ * b * a) at h
  have he := (MulAut.conj a).toMonoidHom.isOfFinOrder h
  simpa only [MulEquiv.coe_toMonoidHom,MulAut.conj_apply,← mul_assoc,mul_inv_cancel,one_mul,
    mul_inv_cancel_right] using he

set_option maxHeartbeats 1000000 in
-- A single free alphabet is transported through the actual labelled deck equivalence.
private theorem opening_leaf_exponent {t : FiniteTree} (S : FiniteRealization t)
    {P' : PeripheralSystem R.val (t.1.numLeaves + 2)}
    (M' : WPSource.GeometricMarkingGroup P')
    (E : Deck R.val ≃* Deck (openingOldReference S).val)
    (hE : ∀ j, IsConj (E (P'.generator j)) (S.cusps.peripheral.generator j))
    (l : Fin (t.1.numLeaves + 1)) :
    ∃ χ : Deck R.val →* Multiplicative ℤ, (χ (P'.generator l.castSucc)).toAdd = 1 ∧
      (∀ j : Fin (t.1.numLeaves + 1), j ≠ l → χ (P'.generator j.castSucc) = 1) ∧
      ∀ A : M'.geometricAut, ∀ b, χ (A.val b) = χ b := by
  let K := (FreeGroup.freeGroupCongr S.leafLabels).trans (finiteOriginFoldWords S.geometry)
  let e := K.trans E.symm
  let g (j : Fin (t.1.numLeaves + 1)) := P'.generator j.castSucc
  have hk (j : Fin (t.1.numLeaves + 1)) :
      K (FreeGroup.of j) = S.cusps.peripheral.generator j.castSucc := by
    apply Subtype.ext
    change (finiteOriginFoldWords S.geometry
      (FreeGroup.freeGroupCongr S.leafLabels (FreeGroup.of j)) : PSL2) = _
    rw [finiteOriginFoldWords_coe,FreeGroup.freeGroupCongr_apply,FreeGroup.map.of,
      openingFoldHom,FreeGroup.lift_apply_of,openingFoldGenerator_zero]
    exact (S.leaf_generator j).symm
  have hc (j : Fin (t.1.numLeaves + 1)) :
      ∃ c, e (FreeGroup.of j) = c * g j * c⁻¹ := by
    obtain ⟨u,hu⟩ := isConj_iff.mp (hE j.castSucc)
    refine ⟨E.symm u,?_⟩
    apply E.injective
    rw [show e (FreeGroup.of j) = E.symm (K (FreeGroup.of j)) from rfl,E.apply_symm_apply,
      hk,map_mul,map_mul,map_inv,E.apply_symm_apply]
    exact hu.symm
  let value (j : Fin (t.1.numLeaves + 1)) := Multiplicative.ofAdd (if j = l then (1 : ℤ) else 0)
  let χ := (FreeGroup.lift value).comp e.symm.toMonoidHom
  have hv (j : Fin (t.1.numLeaves + 1)) : χ (e (FreeGroup.of j)) = value j := by
    simp only [χ,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,e.symm_apply_apply,
      FreeGroup.lift_apply_of]
  have hχ (j : Fin (t.1.numLeaves + 1)) : χ (g j) = value j := by
    obtain ⟨c,hj⟩ := hc j
    have he := hv j
    rw [hj,map_mul,map_mul,map_inv,mul_comm (χ c),mul_inv_cancel_right] at he
    exact he
  refine ⟨χ,?_,?_,?_⟩
  · change (χ (g l)).toAdd = 1
    simp [hχ,value]
  · intro j hj
    change χ (g j) = 1
    rw [hχ]
    simp [value,hj]
  · intro A b
    have hEq : (χ.comp A.val.toMonoidHom).comp e.toMonoidHom = χ.comp e.toMonoidHom := by
      apply FreeGroup.ext_hom
      intro j
      obtain ⟨c,hj⟩ := hc j
      obtain ⟨u,hu⟩ := ((M'.geometric_mem A.val).mp A.property).1 j.castSucc
      change A.val (g j) = u * g j * u⁻¹ at hu
      change χ (A.val (e (FreeGroup.of j))) = χ (e (FreeGroup.of j))
      have hc' (a b : Deck R.val) : χ (a * b * a⁻¹) = χ b := by
        rw [map_mul,map_mul,map_inv,mul_comm (χ a),mul_inv_cancel_right]
      rw [hj,map_mul A.val,map_mul A.val,map_inv A.val,hu,hc',hc',hc']
    obtain ⟨w,rfl⟩ := e.surjective b
    exact DFunLike.congr_fun hEq w

open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.DenseGeometry WP.External WP.External.HyperbolicPacking

section Sphere

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry Ψ}
  {H : HyperbolicCurveGeometry G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  {N : ℕ} {hs : WP.Stable 0 (N + 2)} {W : ClassicalWPTypeSource B 0 (N + 2) hs}
  (J : ClassicalBorderedTypeSource W) {r : ℝ} (hr : 0 < r)

set_option maxHeartbeats 1300000 in
-- The original finite free alphabet supplies the peripheral exponent for every mixed class.
/-- One inhabited original shape gives a free action on the entire
mixed slice at that size, including all its exceptional chart loci. -/
theorem opening_positive_sphere_free (hN : 1 ≤ N) (i : ActualFiniteWPLabelledShape N)
    (x : ActualFiniteWPStrictShapeCell i)
    (z : BorderedWP.MarkedClass W.referencePeripheral (oneBoundaryLengths (N + 2) r))
    (a : MappingClass W.referencePeripheral W.markingGroup)
    (ha : BorderedWP.move _ _ (J.family.action _ (oneBoundaryLengths_nonneg _ _ hr.le))
      a z = z) : a = 1 := by
  rcases i with ⟨⟨s,rfl⟩,_⟩
  let S := actualFiniteWPNormalizedRealization ⟨⟨s, x.val⟩, x.property⟩
  obtain ⟨E,_,_,hE⟩ := exists_actual_finite_wp_reference_marking_reindexed S.val W
    (Equiv.refl _)
  let l : Fin (s.numLeaves + 1) := ⟨1,by omega⟩
  obtain ⟨χ,hχ,hzero,hinv⟩ := opening_leaf_exponent S.val W.markingGroup E hE l
  obtain ⟨ρ,rfl⟩ := Quot.exists_rep z
  have ho := opening_mixed_stabilizer_order
    (J.family.charts _ (oneBoundaryLengths_nonneg (s.numLeaves + 2) r hr.le))
    _ _ ha
  exact opening_pure_fixed_element _ ρ l.castSucc (Fin.castSucc 0)
    (by simp [oneBoundaryLengths,l]) χ hχ (hzero 0 (by simp [l])) hinv a ho ha

/-- No extra stabilizer assumption is needed in the separation test.
Equality of unmarked classes need only recover their original labelled
strict angle codes. -/
theorem opening_separated_of_unmarked_injective (hN : 1 ≤ N)
    (chart : ∀ i : ActualFiniteWPLabelledShape N, ActualFiniteWPStrictShapeCell i →
      BorderedWP.MarkedClass W.referencePeripheral (oneBoundaryLengths (N + 2) r))
    (h : Function.Injective (fun z : Σ i, ActualFiniteWPStrictShapeCell (N := N) i =>
      BorderedWP.forgetMarking _ _ (chart z.1 z.2))) :
    ∀ i j (a : WPSource.MappingClass W.referencePeripheral W.markingGroup),
      (a ≠ 1 ∨ i ≠ j) →
      Disjoint (BorderedWP.move _ _
        (J.family.action _ (oneBoundaryLengths_nonneg (N + 2) r hr.le)) a '' range (chart i))
        (range (chart j)) := by
  intro i j a hn
  apply disjoint_left.mpr
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩ ⟨y,hy⟩
  let C := J.family.action _ (oneBoundaryLengths_nonneg (N + 2) r hr.le)
  have he : (⟨i,x⟩ : Σ i, ActualFiniteWPStrictShapeCell (N := N) i) = ⟨j,y⟩ :=
    h ((C.orbit_fibres (chart i x) (chart j y)).mpr ⟨a,hy.symm⟩)
  obtain ⟨rfl,hxy⟩ := Sigma.mk.inj he
  obtain rfl := eq_of_heq hxy
  exact hn.elim (fun ha => ha (opening_positive_sphere_free J hr hN i x _ a hy.symm))
    (fun hij => hij rfl)

/-- The original WP dictionary gives an occupied strict angle cell,
so the pure action is free everywhere on the positive one-boundary sphere. -/
theorem opening_positive_sphere_stabilizer (hN : 1 ≤ N)
    (z : BorderedWP.MarkedClass W.referencePeripheral (oneBoundaryLengths (N + 2) r)) :
    BorderedWP.actualStabilizer _ _
      (J.family.action _ (oneBoundaryLengths_nonneg _ _ hr.le)) z = ⊥ := by
  let D := actualFiniteWPDictionary W
  let μ := G.wpMeasure 0 (N + 2) (fun _ => 0)
  have hPos : 0 < (μ univ).toReal :=
    WP.V5.CoefficientsVolume.actual_cusp_volume_positive Ψ G 0 (N + 2) hs (by omega)
  let : NeZero μ := ⟨by
    intro he
    rw [he] at hPos
    simp at hPos⟩
  obtain ⟨X,hStrict,hSize,_⟩ := D.geometry_ae.exists
  let i : ActualFiniteWPLabelledShape N := ⟨⟨(D.encode X).1.1,hSize⟩,(D.encode X).2⟩
  let x : ActualFiniteWPStrictShapeCell i := ⟨(D.encode X).1.2,hStrict⟩
  apply le_antisymm _ bot_le
  intro a ha
  exact Subgroup.mem_bot.mpr (opening_positive_sphere_free J hr hN i x z a ha)

open MeasureTheory
open scoped ENNReal

/-- On the actual family it suffices to recover the strict labelled code
from its unmarked image and to check the forward twist contractions.
The marked action is already free on every point of this sphere. -/
theorem opening_mixture_of_unmarked_recovery (hN : 2 ≤ N) :
    ∃ chart : ∀ i : ActualFiniteWPLabelledShape N, ActualFiniteWPStrictShapeCell i →
      BorderedWP.MarkedClass W.referencePeripheral (oneBoundaryLengths (N + 2) r),
      (∀ i, Continuous (chart i)) ∧ (∀ i, Function.Injective (chart i)) ∧
      (∀ i y, PositiveDegreeOneOpeningGeometry J hr i y
        (J.toOriginal _ (oneBoundaryLengths_nonneg _ _ hr.le)
          (BorderedWP.forgetMarking _ _ (chart i y)))) ∧
      (Function.Injective (fun z : Σ i, ActualFiniteWPStrictShapeCell (N := N) i =>
        BorderedWP.forgetMarking _ _ (chart z.1 z.2)) →
      (∀ i, OpeningForwardTwists
        (J.family.coordinates _ (oneBoundaryLengths_nonneg (N + 2) r hr.le)) i (chart i)) →
      let D := actualFiniteWPDictionary W
      let l := oneBoundaryLengths (N + 2) r
      let p := cuspVolume G 0 (N + 2) / wpVolume G 0 (N + 2) l
      ∃ decode : FiniteTree × Equiv.Perm (Fin N) → G.Moduli 0 (N + 2) l,
        Measurable decode ∧ Measurable (decode ∘ D.encode) ∧
        (∀ i y, PositiveDegreeOneOpeningGeometry J hr i y
          (decode (actualFiniteWPLabelledShapeCode i y))) ∧
        0 ≤ 1 - p ∧ 1 - p ≤ r ^ 2 / 16 ∧
        ∃ R : Measure (G.Moduli 0 (N + 2) l), IsProbabilityMeasure R ∧
          oneBoundaryWPProbability G (N + 2) r =
            ENNReal.ofReal p • Measure.map (decode ∘ D.encode) (wpProbability G 0 (N + 2)) +
              ENNReal.ofReal (1 - p) • R) := by
  obtain ⟨chart,hc',hi,hg,hfinal⟩ := opening_mixture_from_forward_twists J hr hN
  refine ⟨chart,hc',hi,hg,?_⟩
  intro hRecover
  exact hfinal (opening_separated_of_unmarked_injective J hr (by omega) chart hRecover)

open WP.V5.Local.MarkedReference WP.V5.Local.CoreMarking

private theorem opening_moduli_of_common_marked_image
    {R : CofiniteSurfaceGroup} {n : ℕ}
    {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (ρ σ : BorderedWP.MarkedRepresentation P L) (he : σ.val.hom.range = ρ.val.hom.range)
    (hg : ∀ j, ∃ c, σ.val.hom (P.generator j) = ρ.val.hom (c * P.generator j * c⁻¹)) :
    BorderedWP.toModuli ρ = BorderedWP.toModuli σ := by
  let E := MonoidHom.ofInjective σ.property.faithful
  let F := MonoidHom.ofInjective ρ.property.faithful
  let J := E.trans (MulEquiv.subgroupCongr he)
  let a : MulAut (Deck R.val) := J.trans F.symm
  have hA (b : Deck R.val) : ρ.val.hom (a b) = σ.val.hom b :=
    congrArg Subtype.val (F.apply_symm_apply (J b))
  apply Quot.sound
  refine ⟨a,⟨?_,?_⟩,1,fun b => by rw [hA,inv_one,one_mul,mul_one]⟩
  · intro j
    obtain ⟨c,hc⟩ := hg j
    exact ⟨c,ρ.property.faithful ((hA _).trans hc)⟩
  · obtain ⟨u,hu,heu⟩ := ρ.property.marking
    obtain ⟨v,hv,hev⟩ := σ.property.marking
    refine ⟨v.trans u.symm,
      plane_isotopicToIdentity_composition hv (plane_isotopicToIdentity_symm hu),?_⟩
    intro b z
    apply u.injective
    change u (u.symm (v ((b : PSL2) • z))) = u ((a b : PSL2) • u.symm (v z))
    rw [u.apply_symm_apply,hev,heu,u.apply_symm_apply,hA]

set_option maxHeartbeats 1100000 in
-- Both gauges use the same original peripheral names and mixed marked image.
/-- On each strict angular input, the physical group and its oriented
peripheral labels determine the opened moduli point uniquely. -/
theorem positive_opening_geometry_unique (i : ActualFiniteWPLabelledShape N)
    (y : ActualFiniteWPStrictShapeCell i)
    {X Y : G.Moduli 0 (N + 2) (oneBoundaryLengths (N + 2) r)}
    (hX : PositiveDegreeOneOpeningGeometry J hr i y X)
    (hY : PositiveDegreeOneOpeningGeometry J hr i y Y) : X = Y := by
  obtain ⟨ρ,hρ,hR,hp⟩ := hX
  obtain ⟨σ,hσ,hS,hq⟩ := hY
  rw [← hρ,← hσ]
  apply congrArg
  apply opening_moduli_of_common_marked_image ρ σ (hS.trans hR.symm)
  intro j
  obtain ⟨c,hc'⟩ := hp j
  obtain ⟨b,hb⟩ := hq j
  let S := actualFiniteWPNormalizedGeometrySource.realize
    (⟨⟨i.1.val, y.val⟩, y.property⟩ : StrictFiniteTree 0)
  let f := (openingFoldRepresentation S (openingStrength r) (openingStrength_pos hr).le).hom
  have hmem : f (b * c⁻¹) ∈ ρ.val.hom.range := by
    rw [hR,← openingFoldRepresentation_range]
    exact ⟨_,rfl⟩
  obtain ⟨a,ha⟩ := hmem
  refine ⟨a,?_⟩
  rw [map_mul ρ.val.hom,map_mul ρ.val.hom,map_inv ρ.val.hom,hc',hb,ha]
  unfold f S
  simp only [map_mul,map_inv]
  group

/-- All choices of a physical decoder agree almost surely
on the actual WP model before normalization. -/
theorem positive_opening_decoders_ae
    (u v : FiniteTree × Equiv.Perm (Fin N) →
      G.Moduli 0 (N + 2) (oneBoundaryLengths (N + 2) r))
    (hu : ∀ i y, PositiveDegreeOneOpeningGeometry J hr i y
      (u (actualFiniteWPLabelledShapeCode i y)))
    (hv : ∀ i y, PositiveDegreeOneOpeningGeometry J hr i y
      (v (actualFiniteWPLabelledShapeCode i y))) :
    let D := actualFiniteWPDictionary W
    u ∘ D.encode =ᵐ[G.wpMeasure 0 (N + 2) (fun _ => 0)] v ∘ D.encode := by
  intro D
  filter_upwards [D.geometry_ae] with X hX
  obtain ⟨hStrict,hSize,_⟩ := hX
  let i : ActualFiniteWPLabelledShape N := ⟨⟨(D.encode X).1.1,hSize⟩,(D.encode X).2⟩
  let x : ActualFiniteWPStrictShapeCell i := ⟨(D.encode X).1.2,hStrict⟩
  exact positive_opening_geometry_unique J hr i x (hu i x) (hv i x)

/-- Consequently the opening law from any physically correct decoder
is intrinsic, including at its null set of exceptional codes. -/
theorem positive_opening_decoders_law
    (u v : FiniteTree × Equiv.Perm (Fin N) →
      G.Moduli 0 (N + 2) (oneBoundaryLengths (N + 2) r))
    (hu : ∀ i y, PositiveDegreeOneOpeningGeometry J hr i y
      (u (actualFiniteWPLabelledShapeCode i y)))
    (hv : ∀ i y, PositiveDegreeOneOpeningGeometry J hr i y
      (v (actualFiniteWPLabelledShapeCode i y))) :
    let D := actualFiniteWPDictionary W
    Measure.map (u ∘ D.encode) (wpProbability G 0 (N + 2)) =
      Measure.map (v ∘ D.encode) (wpProbability G 0 (N + 2)) := by
  intro D
  apply Measure.map_congr
  unfold wpProbability
  apply Measure.ae_smul_measure
  exact positive_opening_decoders_ae J hr u v hu hv

end Sphere

end WP.V5.CuspOpening
