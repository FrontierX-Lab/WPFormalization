import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassBoundary
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassBoundaryCenteredOrigin
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassChartPresentation
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassSmoothFibre

/-! Nodal short Weierstrass fibres over arbitrary characteristic-zero fields. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory MvPolynomial
open WP.Geometry.Prestable
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (K : Type) [Field K] [CharZero K] (r : K)

private abbrev A : K := -3 * r ^ 2
private abbrev B : K := 2 * r ^ 3
private abbrev S := normalizedChartRing K (A K r) (B K r) 2
private abbrev X₀ := normalizedChartVariable K (A K r) (B K r) 2 0
private abbrev Y₀ := normalizedChartVariable K (A K r) (B K r) 2 1

private def centeredComparison : S K r ≃+* boundaryCenteredAlgebra (3 * r) :=
  ((normalizedChartEquiv K (A K r) (B K r) 2).symm.trans (zChartEquiv K (A K r) (B K r))).trans
    (boundaryCenteredEquiv r)

private def normalizedOriginEvaluation : S K r →+* K :=
  (actualBoundaryCenteredOriginEvaluation K (3 * r)).comp (centeredComparison K r).toRingHom

omit [CharZero K] in
private theorem zChartCoordinate (i : Fin 3) :
    zChartEquiv K (A K r) (B K r) (chartCoordinate K (A K r) (B K r) 2 i) =
      (![AdjoinRoot.of (zChartPolynomial (A K r) (B K r)) Polynomial.X,
        AdjoinRoot.root (zChartPolynomial (A K r) (B K r)), 1] :
        Fin 3 → zChartAlgebra (A K r) (B K r)) i := by
  unfold zChartEquiv chartPresentation
  rw [RingEquiv.ofRingHom_apply, chartDehomogenize_coordinate]
  rfl

omit [CharZero K] in
private theorem normalizedOriginEvaluation_ground (c : K) :
    normalizedOriginEvaluation K r (algebraMap K (S K r) c) = c := by
  change actualBoundaryCenteredOriginEvaluation K (3 * r)
    (boundaryCenteredEquiv r (zChartEquiv K (A K r) (B K r)
      ((normalizedChartEquiv K (A K r) (B K r) 2).symm
      (algebraMap K (S K r) c)))) = c
  rw [← normalizedChartEquiv_ground K (A K r) (B K r) 2 c, RingEquiv.symm_apply_apply,
    zChartEquiv_ground, boundaryCenteredEquiv_ground, actualBoundaryCenteredOriginEvaluation_ground]

omit [CharZero K] in
private theorem normalizedOriginEvaluation_x : normalizedOriginEvaluation K r (X₀ K r) = r := by
  change actualBoundaryCenteredOriginEvaluation K (3 * r)
    (boundaryCenteredEquiv r (zChartEquiv K (A K r) (B K r)
      ((normalizedChartEquiv K (A K r) (B K r) 2).symm (X₀ K r)))) = r
  rw [normalizedChartEquiv_symm_variable, zChartCoordinate]
  change actualBoundaryCenteredOriginEvaluation K (3 * r)
    (boundaryCenteredEquiv r (AdjoinRoot.of (zChartPolynomial (A K r) (B K r)) Polynomial.X)) = r
  rw [boundaryCenteredEquiv_x, map_add, actualBoundaryCenteredOriginEvaluation_u,
    actualBoundaryCenteredOriginEvaluation_ground, zero_add]

omit [CharZero K] in
private theorem normalizedOriginEvaluation_y : normalizedOriginEvaluation K r (Y₀ K r) = 0 := by
  change actualBoundaryCenteredOriginEvaluation K (3 * r)
    (boundaryCenteredEquiv r (zChartEquiv K (A K r) (B K r)
      ((normalizedChartEquiv K (A K r) (B K r) 2).symm (Y₀ K r)))) = 0
  rw [normalizedChartEquiv_symm_variable, zChartCoordinate]
  change actualBoundaryCenteredOriginEvaluation K (3 * r)
    (boundaryCenteredEquiv r (AdjoinRoot.root (zChartPolynomial (A K r) (B K r)))) = 0
  rw [boundaryCenteredEquiv_y, actualBoundaryCenteredOriginEvaluation_y]

private def normalizedOrigin : Spec (CommRingCat.of (S K r)) :=
  Spec.map (CommRingCat.ofHom (normalizedOriginEvaluation K r))
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)

omit [CharZero K] in
private theorem normalizedEquation :
    Y₀ K r ^ 2 =
      X₀ K r ^ 3 + algebraMap K (S K r) (A K r) * X₀ K r + algebraMap K (S K r) (B K r) := by
  have h := normalizedChart_equation K (A K r) (B K r) 2
  rw [← normalizedChart_eval K (A K r) (B K r) 2] at h
  simp only [equation, map_sub, map_mul, map_pow, eval₂Hom_X', eval₂Hom_C,
    normalizedChartVariable_self, one_pow, mul_one] at h
  have hA : algebraMap K (S K r) (A K r) =
      algebraMap K (S K r) (-3) * algebraMap K (S K r) r ^ 2 := by
    simp only [A, map_mul, map_pow]
  have hB : algebraMap K (S K r) (B K r) =
      algebraMap K (S K r) 2 * algebraMap K (S K r) r ^ 3 := by
    simp only [B, map_mul, map_pow]
  rw [hA, hB]
  linear_combination h

set_option maxHeartbeats 1800000 in
-- Identifying the original singular prime uses the full quotient coordinate presentation.
private theorem normalizedOrigin_of_partials (hr : r ≠ 0) (p : Spec (CommRingCat.of (S K r)))
    (hy : 2 * Y₀ K r ∈ p.asIdeal)
    (hx : -(3 * X₀ K r ^ 2 + algebraMap K (S K r) (A K r)) ∈ p.asIdeal) :
    p = normalizedOrigin K r := by
  let Q := S K r ⧸ p.asIdeal
  let : p.asIdeal.IsPrime := p.isPrime
  let f := Ideal.Quotient.mk p.asIdeal
  let k := f.comp (algebraMap K (S K r))
  let x := f (X₀ K r)
  let y := f (Y₀ K r)
  let ρ := k r
  have nonzero (c : K) (hc : c ≠ 0) : k c ≠ 0 :=
    fun hz => hc (k.injective (hz.trans k.map_zero.symm))
  have hTwo : (2 : Q) ≠ 0 := by simpa only [map_ofNat] using nonzero 2 (by norm_num)
  have hThree : (3 : Q) ≠ 0 := by simpa only [map_ofNat] using nonzero 3 (by norm_num)
  have hρ : ρ ≠ 0 := nonzero r hr
  have hY : 2 * y = 0 := by
    simpa only [map_mul, map_ofNat] using Ideal.Quotient.eq_zero_iff_mem.mpr hy
  have hy₀ : y = 0 := (mul_eq_zero.mp hY).resolve_left hTwo
  have hx₂ : x ^ 2 = ρ ^ 2 := by
    have hz : 3 * x ^ 2 + -(3 : Q) * ρ ^ 2 = 0 := by
      simpa only [A, map_neg, map_add, map_mul, map_pow, map_ofNat, neg_eq_zero, ρ, k,
        RingHom.comp_apply] using
        Ideal.Quotient.eq_zero_iff_mem.mpr hx
    have hprod : (3 : Q) * (x ^ 2 - ρ ^ 2) = 0 := by linear_combination hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hThree)
  have heq : y ^ 2 = x ^ 3 + (-(3 : Q) * ρ ^ 2) * x + 2 * ρ ^ 3 := by
    simpa only [A, B, map_pow, map_mul, map_add, map_neg, map_ofNat, ρ, k, RingHom.comp_apply] using
      congrArg f (normalizedEquation K r)
  have hxρ : x = ρ := by
    have hCube : x ^ 3 = ρ ^ 2 * x := by rw [pow_succ, hx₂]
    have hprod : (2 : Q) * ρ ^ 2 * (x - ρ) = 0 := by
      rw [hCube, hy₀, zero_pow (by decide : (2 : ℕ) ≠ 0)] at heq
      linear_combination heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hTwo (pow_ne_zero _ hρ)))
  have hEval : f = k.comp (normalizedOriginEvaluation K r) := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      change k c = k (normalizedOriginEvaluation K r (algebraMap K (S K r) c))
      rw [normalizedOriginEvaluation_ground]
    · intro i
      fin_cases i
      · change x = k (normalizedOriginEvaluation K r (X₀ K r))
        rw [hxρ, normalizedOriginEvaluation_x]
      · change y = k (normalizedOriginEvaluation K r (Y₀ K r))
        rw [hy₀, normalizedOriginEvaluation_y, map_zero]
      · change f (normalizedChartVariable K (A K r) (B K r) 2 2) =
          k (normalizedOriginEvaluation K r (normalizedChartVariable K (A K r) (B K r) 2 2))
        simp only [normalizedChartVariable_self, map_one]
  apply PrimeSpectrum.ext
  ext c
  change c ∈ p.asIdeal ↔ normalizedOriginEvaluation K r c ∈ (⊥ : Ideal K)
  rw [Ideal.mem_bot, ← Ideal.Quotient.eq_zero_iff_mem]
  change f c = 0 ↔ normalizedOriginEvaluation K r c = 0
  rw [hEval, RingHom.comp_apply, ← k.map_zero]
  exact k.injective.eq_iff

private def normalizedIntoCurve :
    Spec (CommRingCat.of (S K r)) ⟶ projectiveCurve K (A K r) (B K r) :=
  Spec.map (CommRingCat.ofHom (normalizedChartEquiv K (A K r) (B K r) 2).toRingHom) ≫
    intoCurve K (A K r) (B K r) 2

private def centeredIntoCurve : Spec (CommRingCat.of (boundaryCenteredAlgebra (3 * r))) ⟶
    projectiveCurve K (A K r) (B K r) :=
  Spec.map (CommRingCat.ofHom (centeredComparison K r).toRingHom) ≫ normalizedIntoCurve K r

omit [CharZero K] in
private theorem centeredIntoCurve_ground : centeredIntoCurve K r ≫ toBase K (A K r) (B K r) =
    Spec.map (CommRingCat.ofHom (algebraMap K (boundaryCenteredAlgebra (3 * r)))) := by
  rw [centeredIntoCurve, normalizedIntoCurve, Category.assoc, Category.assoc, intoCurve_toBase,
    ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change boundaryCenteredEquiv r (zChartEquiv K (A K r) (B K r)
      ((normalizedChartEquiv K (A K r) (B K r) 2).symm
        (normalizedChartEquiv K (A K r) (B K r) 2 (chartGround K (A K r) (B K r) 2 a)))) = _
  rw [RingEquiv.symm_apply_apply, zChartEquiv_ground, boundaryCenteredEquiv_ground]
  rfl

private def nodeNeighbourhoodMapEtale {X Y : Scheme.{0}}
    {q : X ⟶ Spec (CommRingCat.of K)} {p : Y ⟶ Spec (CommRingCat.of K)}
    (f : X ⟶ Y) [Etale f] (hf : f ≫ p = q) {x : X}
    (N : NodeNeighbourhood q x) : NodeNeighbourhood p (f x) where
  U := N.U
  toCurve := N.toCurve ≫ f
  toNode := N.toNode
  curveEtale := by
    let := N.curveEtale
    infer_instance
  nodeEtale := N.nodeEtale
  point := N.point
  curve_point := by
    simpa only [Scheme.Hom.comp_apply] using congrArg f N.curve_point
  origin_point := N.origin_point
  ground_square := by
    rw [Category.assoc, hf]
    exact N.ground_square

omit [CharZero K] in
private theorem centeredIntoCurve_isEtale : Etale (centeredIntoCurve K r) := by
  let : Etale (Spec.map (CommRingCat.ofHom (centeredComparison K r).toRingHom)) := by
    change Etale (Scheme.Spec.mapIso (centeredComparison K r).toCommRingCatIso.op).hom
    infer_instance
  let : Etale (Spec.map
      (CommRingCat.ofHom (normalizedChartEquiv K (A K r) (B K r) 2).toRingHom)) := by
    change Etale (Scheme.Spec.mapIso
      (normalizedChartEquiv K (A K r) (B K r) 2).toCommRingCatIso.op).hom
    infer_instance
  let : IsOpenImmersion (intoCurve K (A K r) (B K r) 2) := by unfold intoCurve; infer_instance
  unfold centeredIntoCurve normalizedIntoCurve
  infer_instance

set_option maxHeartbeats 550000 in
-- The point is transported by the actual composite of the two affine ring maps.
omit [CharZero K] in
private theorem centeredIntoCurve_origin :
    centeredIntoCurve K r
        (Spec.map (CommRingCat.ofHom (actualBoundaryCenteredOriginEvaluation K (3 * r)))
          (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)) =
      normalizedIntoCurve K r (normalizedOrigin K r) := by
  let p : Spec (CommRingCat.of K) := ⟨⊥, Ideal.isPrime_bot⟩
  let e := CommRingCat.ofHom (actualBoundaryCenteredOriginEvaluation K (3 * r))
  let c := CommRingCat.ofHom (centeredComparison K r).toRingHom
  let g := normalizedIntoCurve K r
  have h : Spec.map e ≫ Spec.map c ≫ g = Spec.map (c ≫ e) ≫ g :=
    (Category.assoc (Spec.map e) (Spec.map c) g).symm.trans
      (congrArg (fun f : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (S K r)) => f ≫ g)
        (Spec.map_comp c e).symm)
  change (Spec.map e ≫ Spec.map c ≫ g) p = (Spec.map (c ≫ e) ≫ g) p
  exact congrArg (fun f : Spec (CommRingCat.of K) ⟶ projectiveCurve K (A K r) (B K r) => f p) h

private theorem normalizedOrigin_neighbourhood (hr : r ≠ 0) :
    Nonempty (NodeNeighbourhood (toBase K (A K r) (B K r))
      (normalizedIntoCurve K r (normalizedOrigin K r))) := by
  obtain ⟨N⟩ := actualBoundaryCenteredNode_neighbourhood K (3 * r) (mul_ne_zero (by norm_num) hr)
  let : Etale (centeredIntoCurve K r) := centeredIntoCurve_isEtale K r
  let E := nodeNeighbourhoodMapEtale K (centeredIntoCurve K r) (centeredIntoCurve_ground K r) N
  exact ⟨(centeredIntoCurve_origin K r) ▸ E⟩

set_option maxHeartbeats 1400000 in
-- The original affine chart and the marked chart give separate geometric point cases.
/-- The literal boundary cubic is nodal over every characteristic-zero ground field. -/
theorem projectiveCurve_boundary_atWorstNodal_overField (hr : r ≠ 0) :
    AtWorstNodal (toBase K (A K r) (B K r)) := by
  intro p
  by_cases hOpen : p ∈ chartOpen K (A K r) (B K r) 2
  · let : IsOpenImmersion (intoCurve K (A K r) (B K r) 2) := by
      unfold intoCurve
      infer_instance
    have hRange : (intoCurve K (A K r) (B K r) 2).opensRange = chartOpen K (A K r) (B K r) 2 :=
      Proj.opensRange_awayι (grading K (A K r) (B K r)) (variableClass K (A K r) (B K r) 2)
        (variableClass_degree_one K (A K r) (B K r) 2) Nat.zero_lt_one
    obtain ⟨q, rfl⟩ := hRange.symm ▸ hOpen
    let E := Scheme.Spec.mapIso (normalizedChartEquiv K (A K r) (B K r) 2).toCommRingCatIso.op
    obtain ⟨t, rfl⟩ := E.hom.surjective q
    change SmoothAt (toBase K (A K r) (B K r)) (normalizedIntoCurve K r t) ∨
      Nonempty (NodeNeighbourhood (toBase K (A K r) (B K r)) (normalizedIntoCurve K r t))
    by_cases hy : 2 * Y₀ K r ∈ t.asIdeal
    · by_cases hx : -(3 * X₀ K r ^ 2 + algebraMap K (S K r) (A K r)) ∈ t.asIdeal
      · right
        rw [normalizedOrigin_of_partials K r hr t hy hx]
        exact normalizedOrigin_neighbourhood K r hr
      · exact Or.inl (affine_smoothAt_of_partial_notMem K (A K r) (B K r) t (Or.inr hx))
    · exact Or.inl (affine_smoothAt_of_partial_notMem K (A K r) (B K r) t (Or.inl hy))
  · left
    have hMark : p ∈ Set.range (mark K (A K r) (B K r)) :=
      (range_mark_eq_complement_affineChart K (A K r) (B K r)).symm ▸ hOpen
    obtain ⟨q, rfl⟩ := hMark
    refine ⟨Spec (CommRingCat.of (SmoothMarkRing K (A K r) (B K r))),
      smoothMarkIntoCurve K (A K r) (B K r),
      smoothMarkIntoCurve_isOpenImmersion K (A K r) (B K r), smoothMarkLift K (A K r) (B K r) q, ?_,
      smoothMarkIntoCurve_relativeDimensionOne K (A K r) (B K r)⟩
    exact congrArg (fun g : Spec (CommRingCat.of K) ⟶ projectiveCurve K (A K r) (B K r) => g q)
      (smoothMarkLift_factor K (A K r) (B K r))

private theorem boundaryParameterOfDiscriminantZero {a b : K}
    (hΔ : (actualShortWeierstrass a b).Δ = 0) (hPair : a ≠ 0 ∨ b ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ a = -3 * t ^ 2 ∧ b = 2 * t ^ 3 := by
  rw [actualShortWeierstrass_discriminant] at hΔ
  have h : (4 : K) * a ^ 3 + 27 * b ^ 2 = 0 :=
    (mul_eq_zero.mp hΔ).resolve_left (by norm_num)
  have hA : a ≠ 0 := by
    intro hA₀
    rw [hA₀] at h
    have hB₂ : b ^ 2 = 0 :=
      (mul_eq_zero.mp (by simpa using h : (27 : K) * b ^ 2 = 0)).resolve_left (by norm_num)
    exact hPair.elim (fun hA' => hA' hA₀) (fun hB' => hB' (eq_zero_of_pow_eq_zero hB₂))
  have hDenom : 2 * a ≠ 0 := mul_ne_zero (by norm_num) hA
  let t := -3 * b / (2 * a)
  have h2 : t ^ 2 = -a / 3 := by
    dsimp only [t]
    rw [div_pow]
    apply (div_eq_div_iff (pow_ne_zero 2 hDenom) (by norm_num)).2
    linear_combination h
  have h3 : t ^ 3 = b / 2 := by
    calc
      t ^ 3 = t * t ^ 2 := by ring
      _ = (-3 * b / (2 * a)) * (-a / 3) := congrArg (fun z : K => t * z) h2
      _ = b / 2 := by
        rw [div_mul_div_comm]
        apply (div_eq_div_iff (mul_ne_zero hDenom (by norm_num)) (by norm_num)).2
        ring
  have hA' : a = -3 * t ^ 2 := by rw [h2]; ring
  have hB' : b = 2 * t ^ 3 := by rw [h3]; ring
  exact ⟨t, fun ht => hA (by simpa [ht] using hA'), hA', hB'⟩

/-- The literal short cubic of any nonzero coefficient pair has at worst nodes over
its original characteristic-zero field. -/
theorem projectiveCurve_atWorstNodal_of_ne_pair_zero_overField (a b : K)
    (hNe : a ≠ 0 ∨ b ≠ 0) : AtWorstNodal (toBase K a b) := by
  by_cases h : 4 * a ^ 3 + 27 * b ^ 2 = 0
  · have hDelta : (actualShortWeierstrass a b).Δ = 0 := by
      rw [actualShortWeierstrass_discriminant, h, mul_zero]
    obtain ⟨t, ht, ha, hb⟩ := boundaryParameterOfDiscriminantZero K hDelta hNe
    rw [ha, hb]
    exact projectiveCurve_boundary_atWorstNodal_overField K t ht
  · exact fun p => Or.inl (projectiveCurve_smoothAt_of_discriminant_ne_zero K a b h p)

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
