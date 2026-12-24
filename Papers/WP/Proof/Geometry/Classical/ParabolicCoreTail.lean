import Papers.WP.Proof.Geometry.InvariantConvexDomainAxes
import Mathlib.Algebra.Order.Floor.Ring
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.CoreInvariance
import Papers.WP.Proof.Local.UniformPrimitive.CanonicalBridge
import Papers.WP.Proof.Geometry.ActualParabolicCusp
import Papers.WP.Proof.Geometry.ParabolicPairTrace

noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane MatrixGroups Topology
open WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain

namespace WP.V5.Stage1.ParabolicCoreTailClassical

/-- Affine coordinates for the same Klein convexity in the original upper half plane. -/
private def horoballPlaneCoordinates (z : ℍ) : ℝ × ℝ :=
  (z.re, z.re ^ 2 + z.im ^ 2)

private theorem convex_horoballPlaneCoordinates (C : Set ℍ) (hC : GeodesicallyConvex C) :
    Convex ℝ (horoballPlaneCoordinates '' C) := by
  have hK := convex_klein_image C hC
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hsum
  let u := a * p.re + b * q.re
  let v := a * (p.re ^ 2 + p.im ^ 2) + b * (q.re ^ 2 + q.im ^ 2)
  have hGap : v - u ^ 2 = a * p.im ^ 2 + b * q.im ^ 2 +
      a * b * (p.re - q.re) ^ 2 := by
    have hb' : b = 1 - a := by linarith only [hsum]
    dsimp [v, u]
    rw [hb']
    ring
  have hv : 0 < v - u ^ 2 := by
    rw [hGap]
    have hA := mul_nonneg ha (sq_nonneg p.im)
    have hB := mul_nonneg hb (sq_nonneg q.im)
    have hcross := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p.re - q.re))
    rcases eq_or_lt_of_le ha with h | h
    · have hb' : 0 < b := by linarith only [hsum, h]
      linarith only [hA, hcross, mul_pos hb' (sq_pos_of_pos q.im_pos)]
    · linarith only [hB, hcross, mul_pos h (sq_pos_of_pos p.im_pos)]
  let z : ℍ := ⟨⟨u, Real.sqrt (v - u ^ 2)⟩, Real.sqrt_pos.2 hv⟩
  have hsz : z.re ^ 2 + z.im ^ 2 = v := by
    change u ^ 2 + Real.sqrt (v - u ^ 2) ^ 2 = v
    rw [Real.sq_sqrt hv.le]
    ring
  have hD : kleinDenom z = v + 1 := by
    unfold kleinDenom
    rw [hsz]
  let A := a * kleinDenom p / kleinDenom z
  let B := b * kleinDenom q / kleinDenom z
  have hA : 0 ≤ A := div_nonneg (mul_nonneg ha (kleinDenom_pos p).le) (kleinDenom_pos z).le
  have hB : 0 ≤ B := div_nonneg (mul_nonneg hb (kleinDenom_pos q).le) (kleinDenom_pos z).le
  have hAB : A + B = 1 := by
    dsimp only [A, B]
    rw [← add_div, div_eq_one_iff_eq (kleinDenom_pos z).ne', hD]
    unfold kleinDenom
    dsimp only [v]
    linarith only [hsum]
  have hZ : klein z = A • klein p + B • klein q := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
      change 2 * u / kleinDenom z =
        A * (2 * p.re / kleinDenom p) + B * (2 * q.re / kleinDenom q)
      dsimp only [A, B, u]
      field_simp [(kleinDenom_pos p).ne', (kleinDenom_pos q).ne',
        (kleinDenom_pos z).ne']
      <;> ring
    · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
      change (z.re ^ 2 + z.im ^ 2 - 1) / kleinDenom z =
        A * ((p.re ^ 2 + p.im ^ 2 - 1) / kleinDenom p) +
        B * ((q.re ^ 2 + q.im ^ 2 - 1) / kleinDenom q)
      rw [hsz]
      dsimp only [A, B]
      have h : a * (p.re ^ 2 + p.im ^ 2 - 1) + b * (q.re ^ 2 + q.im ^ 2 - 1) = v - 1 := by
        dsimp only [v]
        linarith only [hsum]
      have hCancel (c y d : ℝ) (hd : d ≠ 0) :
          (c * d / kleinDenom z) * (y / d) = c * y / kleinDenom z := by
        field_simp [hd, (kleinDenom_pos z).ne']
        <;> ring
      rw [hCancel _ _ _ (kleinDenom_pos p).ne', hCancel _ _ _ (kleinDenom_pos q).ne',
        ← add_div, h]
  have hzC : z ∈ C := by
    obtain ⟨w, hwC, hw⟩ := hK
      (mem_image_of_mem klein hp) (mem_image_of_mem klein hq) hA hB hAB
    exact (klein_injective (hw.trans hZ.symm)) ▸ hwC
  refine ⟨z, hzC, Prod.ext ?_ ?_⟩
  · rfl
  · exact hsz

/-- A geodesically convex set that contains one full horizontal lattice
orbit contains a full, explicitly bounded high horoball. -/
theorem mem_convex_of_horizontal_lattice
    (C : Set ℍ) (hC : GeodesicallyConvex C) (p : ℍ) {d : ℝ} (hd : 0 < d)
    (hOrbit : ∀ k : ℤ, ((k : ℝ) * d) +ᵥ p ∈ C) :
    ∀ z : ℍ, p.im + d < z.im → z ∈ C := by
  let coord := horoballPlaneCoordinates
  have hConv : Convex ℝ (coord '' C) := convex_horoballPlaneCoordinates C hC
  have hRow (k : ℤ) :
      (p.re + (k : ℝ) * d, (p.re + (k : ℝ) * d) ^ 2 + p.im ^ 2) ∈ coord '' C := by
    refine ⟨_, hOrbit k, ?_⟩
    simp [coord, horoballPlaneCoordinates, UpperHalfPlane.vadd_re, UpperHalfPlane.vadd_im,
      add_comm]
  intro z hz
  let x := z.re
  let k : ℤ := ⌊(x - p.re) / d⌋
  let l := p.re + (k : ℝ) * d
  let r := l + d
  have hl : l ≤ x := by
    have h := (le_div_iff₀ hd).mp (Int.floor_le ((x - p.re) / d))
    dsimp [l, k]
    linarith
  have hr : x ≤ r := by
    have h := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one ((x - p.re) / d))
    dsimp [r, l, k]
    linarith
  let v (L R : ℝ) := x ^ 2 + p.im ^ 2 + (x - L) * (R - x)
  have hBetween (L R : ℝ) (hL : L ≤ x) (hR : x ≤ R) (hLR : L < R)
      (hrowL : (L, L ^ 2 + p.im ^ 2) ∈ coord '' C)
      (hrowR : (R, R ^ 2 + p.im ^ 2) ∈ coord '' C) : (x, v L R) ∈ coord '' C := by
    let a := (R - x) / (R - L)
    let b := (x - L) / (R - L)
    have hD := sub_pos.mpr hLR
    have hA : 0 ≤ a := div_nonneg (sub_nonneg.mpr hR) hD.le
    have hB : 0 ≤ b := div_nonneg (sub_nonneg.mpr hL) hD.le
    have hAB : a + b = 1 := by
      dsimp [a, b]
      field_simp [hD.ne']
      <;> ring
    convert hConv hrowL hrowR hA hB hAB using 1
    apply Prod.ext <;> dsimp [v, a, b] <;> field_simp [hD.ne'] <;> ring
  have hRowL := hRow k
  have hRowR : (r, r ^ 2 + p.im ^ 2) ∈ coord '' C := by
    have h : p.re + ((k + 1 : ℤ) : ℝ) * d = r := by
      push_cast
      dsimp [r, l]
      ring
    simpa only [h] using hRow (k + 1)
  have hLow := hBetween l r hl hr (lt_add_of_pos_right l hd) hRowL hRowR
  have hvLow : v l r ≤ x ^ 2 + z.im ^ 2 := by
    have h₁ : 0 ≤ x - l := sub_nonneg.mpr hl
    have h₂ : x - l ≤ d := by dsimp [r] at hr; linarith
    have h₃ : 0 ≤ r - x := sub_nonneg.mpr hr
    have h₄ : r - x ≤ d := by dsimp [r]; linarith
    have hprod := mul_le_mul h₂ h₄ h₃ hd.le
    dsimp [v]
    have hsq := pow_le_pow_left₀ (add_nonneg p.im_pos.le hd.le) hz.le 2
    nlinarith only [hprod, mul_nonneg p.im_pos.le hd.le, hsq]
  obtain ⟨n, hn⟩ := exists_nat_gt (z.im / d)
  let N := (n : ℝ) * d
  have hN : 0 ≤ N := mul_nonneg (Nat.cast_nonneg _) hd.le
  have hZN : z.im < N := (div_lt_iff₀ hd).mp hn
  let L := l - N
  let R := r + N
  have hL : L ≤ x := (sub_le_self _ hN).trans hl
  have hR : x ≤ R := hr.trans (le_add_of_nonneg_right hN)
  have hLR : L < R :=
    lt_of_le_of_lt (sub_le_self _ hN) ((lt_add_of_pos_right l hd).trans_le (le_add_of_nonneg_right hN))
  have hRowFarLeft : (L, L ^ 2 + p.im ^ 2) ∈ coord '' C := by
    have h : p.re + ((k - (n : ℤ) : ℤ) : ℝ) * d = L := by push_cast; dsimp [L, l, N]; ring
    simpa only [h] using hRow (k - n)
  have hRowFarRight : (R, R ^ 2 + p.im ^ 2) ∈ coord '' C := by
    have h : p.re + ((k + 1 + (n : ℤ) : ℤ) : ℝ) * d = R := by
      push_cast
      dsimp [R, r, l, N]
      ring
    simpa only [h] using hRow (k + 1 + n)
  have hHigh := hBetween L R hL hR hLR hRowFarLeft hRowFarRight
  have hvHigh : x ^ 2 + z.im ^ 2 ≤ v L R := by
    have ha : N ≤ x - L := by dsimp [L]; linarith only [hl]
    have hb : N ≤ R - x := by dsimp [R]; linarith only [hr]
    have hprod := mul_le_mul ha hb hN (hN.trans ha)
    dsimp [v]
    have hsq := pow_le_pow_left₀ z.im_pos.le hZN.le 2
    nlinarith only [hprod, sq_nonneg p.im, hsq]
  have hSeg : x ^ 2 + z.im ^ 2 ∈ segment ℝ (v l r) (v L R) := by
    rw [segment_eq_Icc (hvLow.trans hvHigh)]
    exact ⟨hvLow, hvHigh⟩
  obtain ⟨a, b, ha, hb, hab, hval⟩ := hSeg
  have hmem := hConv hLow hHigh ha hb hab
  have he : a • (x, v l r) + b • (x, v L R) = coord z := by
    apply Prod.ext
    · change a * x + b * x = x
      rw [← add_mul, hab, one_mul]
    · exact hval
  rw [he] at hmem
  obtain ⟨w, hw, hEq⟩ := hmem
  have hre := congrArg Prod.fst hEq
  have him := congrArg Prod.snd hEq
  change w.re = z.re at hre
  change w.re ^ 2 + w.im ^ 2 = z.re ^ 2 + z.im ^ 2 at him
  rw [hre] at him
  have hheight : w.im = z.im :=
    (sq_eq_sq₀ w.im_pos.le z.im_pos.le).mp (by linarith only [him])
  exact (UpperHalfPlane.ext_re_im hre hheight) ▸ hw

end WP.V5.Stage1.ParabolicCoreTailClassical

noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.ParabolicCoreTailClassical

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

/-- A noncyclic free discrete action containing an actual parabolic element
contains a hyperbolic element. The calculation is within the given lift. -/
private theorem exists_hyperbolic_of_noncyclic_parabolic
    (D : Subgroup SL(2, ℝ)) [DiscreteTopology D] [IsCancelSMul D ℍ]
    (hD : ¬ IsCyclic D) (γ : D) (hγ : γ ≠ 1)
    (ht : |Matrix.trace (γ : SL(2, ℝ)).val| = 2)
    (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) :
    ∃ δ : D, 2 < |Matrix.trace (δ : SL(2, ℝ)).val| := by
  by_contra! hNo
  let e := MulAut.conj P⁻¹
  have he (A : SL(2, ℝ)) : e A = inFrame P A := by
    simp [e, inFrame]
  have hTrace (a : D) : |Matrix.trace (e (a : SL(2, ℝ))).val| = 2 := by
    rw [he, trace_inFrame]
    exact le_antisymm (hNo a) (abs_trace_ge_two_of_mem D a a.property)
  let A := e (γ : SL(2, ℝ))
  have hAForm : A = unipotent q ∨ A = -unipotent q := by
    dsimp only [A]
    rwa [he]
  have hA0 : A 1 0 = 0 := by
    rcases hAForm with h | h
    · simp [h, unipotent]
    · rw [h]
      change (-(unipotent q).val) 1 0 = 0
      simp [unipotent]
  have hAdiag : A 0 0 = A 1 1 := by
    rcases hAForm with h | h
    · simp [h, unipotent]
    · rw [h]
      change (-(unipotent q).val) 0 0 = (-(unipotent q).val) 1 1
      simp [unipotent]
  have hCom (η : D) : Commute η γ := by
    let B := e (η : SL(2, ℝ))
    have hBAbs : |Matrix.trace B.val| = 2 := hTrace η
    have hBSq : (Matrix.trace B.val) ^ 2 = 4 := by
      rw [← sq_abs, hBAbs]
      norm_num
    have hPlus : 2 ≤ |Matrix.trace (A * B).val| := by
      simpa only [Subgroup.coe_mul, map_mul, A, B] using (hTrace (γ * η)).ge
    have hMinus : 2 ≤ |Matrix.trace (A⁻¹ * B).val| := by
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, A, B]
        using (hTrace (γ⁻¹ * η)).ge
    have hProductAbs : |Matrix.trace (A * B * A⁻¹ * B⁻¹).val| = 2 := by
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, A, B]
        using hTrace (γ * η * γ⁻¹ * η⁻¹)
    have hDefect : Matrix.trace (A * B * A⁻¹ * B⁻¹).val - 2 =
        (A 0 1 * B 1 0) ^ 2 := by
      rw [trace_commutator_sub_two]
      simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
        hA0, ← hAdiag]
      ring
    have hZero : Matrix.trace (A * B * A⁻¹ * B⁻¹).val - 2 = 0 := by
      have hUpper := (abs_le.mp hProductAbs.le).2
      linarith only [hDefect, hUpper, sq_nonneg (A 0 1 * B 1 0)]
    have hSmall : |Matrix.trace (A * B * A⁻¹ * B⁻¹).val - 2| < 4 := by
      rw [hZero]
      norm_num
    have hFrame := commute_parabolic_of_small_defect A B hA0 hAdiag hBSq hPlus hMinus hSmall
    change η * γ = γ * η
    apply Subtype.ext
    apply e.injective
    simpa only [Subgroup.coe_mul, map_mul, A, B] using hFrame.symm.eq
  obtain ⟨δ, _, _, _, _, _, hC⟩ := exists_actual_parabolic_root D γ hγ ht
  apply hD
  refine isCyclic_iff_exists_zpowers_eq_top.mpr ⟨δ, eq_top_iff.mpr ?_⟩
  intro η _
  obtain ⟨k, hk⟩ := (hC η).mp (hCom η)
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, hk.symm⟩

/-- A noncyclic free discrete real lift has an actual hyperbolic element. -/
theorem exists_actual_hyperbolic_of_noncyclic
    (D : Subgroup SL(2, ℝ)) [DiscreteTopology D] [IsCancelSMul D ℍ]
    (hD : ¬ IsCyclic D) : ∃ δ : D, 2 < |Matrix.trace (δ : SL(2, ℝ)).val| := by
  have hNon : Nontrivial D := by
    rcases subsingleton_or_nontrivial D with hSub | hh
    · let : Subsingleton D := hSub
      apply (hD (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨1,?_⟩)).elim
      ext z
      simp only [Subsingleton.elim z 1, Subgroup.one_mem]
    · exact hh
  obtain ⟨γ,hγ⟩ := exists_ne (1 : D)
  rcases lt_or_eq_of_le (abs_trace_ge_two_of_mem D γ γ.property) with hh | hh
  · exact ⟨γ,hh⟩
  · obtain ⟨P,q,hP⟩ := exists_signed_unipotent_frame γ hh.symm
    exact exists_hyperbolic_of_noncyclic_parabolic D hD γ hγ hh.symm P q hP

/-- The original high horoball of the actual frame lies in the same closed
convex hull of genuine hyperbolic axes. -/
theorem actual_parabolic_tail_in_core :
  ∀ (Γ : SurfaceGroup) (l : SL2Lift Γ.val.group),
    Γ.val.group.FG → ¬IsCyclic Γ.val.group →
    ∀ (γ : l.group), γ ≠ 1 →
    |Matrix.trace (γ : SL(2,ℝ)).val|=2 →
    ∀ (P : SL(2,ℝ)) (q : ℝ), q ≠ 0 →
      (inFrame P γ=unipotent q ∨ inFrame P γ= -unipotent q) →
      ∃ Y : ℝ, 0 < Y ∧ ∀ z : ℍ, Y < z.im → P • z ∈ CoreCover.coreDomain Γ.val.group := by
  intro Γ l _ hnc γ hγ ht P q hq hform
  let : DiscreteTopology Γ.val.group := Γ.property.1
  let : IsCancelSMul Γ.val.group ℍ :=
    WP.V5.Local.UniformPrimitiveProof.free_psl_of_discrete_torsionFree Γ.val.group Γ.property.2
  let : DiscreteTopology l.group := CoherentLift.lift_discrete Γ.val.group l
  let : IsCancelSMul l.group ℍ := CoherentLift.lift_free Γ.val.group l
  have hncSL : ¬ IsCyclic l.group := fun h => hnc (l.equivalence.isCyclic.mp h)
  obtain ⟨δ, hδ⟩ := exists_hyperbolic_of_noncyclic_parabolic l.group hncSL γ hγ ht P q hform
  let g := l.equivalence δ
  have hAx : IsAxial (g : PSL2) := (l.projects δ) ▸ (isAxial_mk_iff _).mpr hδ
  obtain ⟨axis, hIso, length, hLength, hShift⟩ := hAx
  have hCore : axis 0 ∈ CoreCover.coreDomain Γ.val.group := by
    apply CoreCover.axisSet_subset_core _ _ g.property ⟨axis, hIso, length, hLength, hShift⟩
    rw [axisSet_eq_range _ axis hIso length hLength hShift]
    exact mem_range_self 0
  let C : Set ℍ := (fun z : ℍ => P • z) ⁻¹' CoreCover.coreDomain Γ.val.group
  let p := P⁻¹ • axis 0
  have hp : p ∈ C := by
    show P • p ∈ CoreCover.coreDomain Γ.val.group
    dsimp only [p]
    rwa [smul_inv_smul]
  have hConv : GeodesicallyConvex C := by
    intro b hb s t hs ht' r hr
    exact CoreCover.coreDomain_convex Γ.val.group
      (fun w => P • b w) ((isometry_smul ℍ P).comp hb) s t hs ht' r hr
  have hInv (k : ℤ) : ((k : ℝ) * q) +ᵥ p ∈ C := by
    have hPower : inFrame P ((γ : SL(2, ℝ)) ^ k) = (inFrame P γ) ^ k := by
      change P⁻¹ * ((γ : SL(2, ℝ)) ^ k) * P = (P⁻¹ * (γ : SL(2, ℝ)) * P) ^ k
      simpa [MulAut.conj_apply] using map_zpow (MulAut.conj P⁻¹) (γ : SL(2, ℝ)) k
    have hAct := zpow_horizontal_action (inFrame P γ) q
      (signed_unipotent_action _ _ hform) k p
    change P • (((k : ℝ) * q) +ᵥ p) ∈ CoreCover.coreDomain Γ.val.group
    rw [← hAct, ← hPower]
    have hConj : P * inFrame P ((γ : SL(2, ℝ)) ^ k) = ((γ : SL(2, ℝ)) ^ k) * P := by
      simp only [inFrame]
      group
    rw [← mul_smul, hConj, mul_smul]
    have h := FGCore.core_invariant Γ.val.group l (γ ^ k) (P • p) hp
    change ((γ ^ k : l.group) : SL(2, ℝ)) • (P • p) ∈ CoreCover.coreDomain Γ.val.group at h
    simpa only [Subgroup.coe_zpow] using h
  have hLattice (k : ℤ) : ((k : ℝ) * |q|) +ᵥ p ∈ C := by
    by_cases h : 0 ≤ q
    · simpa only [abs_of_nonneg h] using hInv k
    · simpa only [abs_of_nonpos (le_of_not_ge h), Int.cast_neg, neg_mul, mul_neg] using hInv (-k)
  refine ⟨p.im + |q|, add_pos p.im_pos (abs_pos.mpr hq), ?_⟩
  intro z hz
  exact mem_convex_of_horizontal_lattice C hConv p (abs_pos.mpr hq) hLattice z hz

end WP.V5.Stage1.ParabolicCoreTailClassical
