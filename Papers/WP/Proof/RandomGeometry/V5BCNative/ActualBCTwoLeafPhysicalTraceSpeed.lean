import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafLengthTraceMeasure

/-! Express the exact signed crossing trace as a physical PSL observable
near the undeformed original surface. This uses its negative SL sign only
to read the absolute trace from the physical Poincaré length. -/

noncomputable section
set_option autoImplicit false

open Filter
open scoped MatrixGroups UpperHalfPlane Topology

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.FN WP.V5.Local.CoreMarking
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification

local notation "q" => (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)) : SL(2, ℝ) →* PSL2)

/-- The physical trace observable for an original PSL crossing word. -/
def bcPhysicalShiftedTrace (g : PSL2) : ℝ := 2 + 2 * Real.cosh (physicalLength g / 2)

/-- A negatively signed axial SL trace reads the same physical original
PSL observable, with the exact shift. -/
theorem bc_physical_shifted_trace_eq_of_negative_trace (M : SL(2, ℝ))
    (hM : Matrix.trace M.val < -2) :
    bcPhysicalShiftedTrace (q M) = 2 - Matrix.trace M.val := by
  have hAx : 2 < |Matrix.trace M.val| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have h := abs_trace_eq_cosh_translationLength M hAx
  rw [abs_of_neg (by linarith)] at h
  change 2 + 2 * Real.cosh (translationLength M / 2) = _
  rw [← h]
  ring

private theorem bc_physical_shifted_trace_hasDerivAt (M : ℝ → SL(2, ℝ)) (v : ℝ)
    (h : HasDerivAt (fun t => 2 - Matrix.trace (M t).val) v 0)
    (h₀ : 4 < 2 - Matrix.trace (M 0).val) :
    HasDerivAt (fun t => bcPhysicalShiftedTrace (q (M t))) v 0 := by
  apply h.congr_of_eventuallyEq
  filter_upwards [h.continuousAt (eventually_gt_nhds h₀)] with t ht
  change 4 < 2 - Matrix.trace (M t).val at ht
  exact bc_physical_shifted_trace_eq_of_negative_trace _ (by linarith)

private theorem bc_two_leaf_shifted_crossing_trace_gt_four (p : ℝ × ℝ) :
    4 < (bcTwoLeafTracePair p).2 := by
  let x := Real.exp p.1
  let y := Real.exp p.2
  have hx : 0 < x := Real.exp_pos _
  have hy : 0 < y := Real.exp_pos _
  change 4 < (x+y+1)^2/y
  apply (lt_div_iff₀ hy).mpr
  nlinarith only [sq_nonneg (y-1),sq_nonneg x,mul_pos hx hy,hx]

/-- The literal original two-leaf axial deformation has the same signed
derivative for the genuine physical crossing-word trace observable. -/
theorem actual_bc_two_leaf_physical_crossing_trace_speed (p : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) (D : DevelopingAtlas (.inl (actualBCTwoLeafTree p))) :
    let t := actualBCTwoLeafTree p
    let v := addressVertex (.inl t) [] (by rfl)
    let vL := addressVertex (.inl t) [false] (by rfl)
    let vR := addressVertex (.inl t) [true] (by rfl)
    let x := vertexLambdas (.inl t) v 1
    let y := vertexLambdas (.inl t) v 2
    let B := bcChildFoldSL 2 (-Real.log x)
    let C := bcChildFoldSL 0 (Real.log (x/y))
    let g := foldGenerator D vL * foldGenerator D vR
    ∃ P : SL(2, ℝ),
      physicalAxisTranslation P (physicalLength g) = (D.chart v)⁻¹ * g * D.chart v ∧
      HasDerivAt (fun s : ℝ => bcPhysicalShiftedTrace
        (q C * physicalAxisTranslation P s * q B * (physicalAxisTranslation P s)⁻¹))
        (-bcTwoLeafAxialTraceSpeed p) 0 := by
  intro t v vL vR x y B C g
  obtain ⟨hLen,P,hNorm,hBase,hD⟩ := actual_bc_two_leaf_length_crossing_trace_physical p hp D
  refine ⟨P,?_ ,?_⟩
  · rwa [hLen] at hNorm
  · let M (s : ℝ) := C * (P * diagonal s * P⁻¹) * B * (P * diagonal s * P⁻¹)⁻¹
    have h₀ : 4 < 2 - Matrix.trace (M 0).val := by
      change 4 < bcAxialCrossingTrace C B P 0
      rw [hBase]
      exact bc_two_leaf_shifted_crossing_trace_gt_four _
    have hd : HasDerivAt (fun s : ℝ => bcPhysicalShiftedTrace (q (M s)))
        (-bcTwoLeafAxialTraceSpeed p) 0 := bc_physical_shifted_trace_hasDerivAt M _ hD h₀
    apply hd.congr_of_eventuallyEq
    filter_upwards with s
    let T := P * diagonal s * P⁻¹
    change bcPhysicalShiftedTrace (q C * q T * q B * (q T)⁻¹) = bcPhysicalShiftedTrace (q (M s))
    simp only [M,map_mul,map_inv,T]


/-- Conjugating a literal based crossing word preserves its physical trace. -/
theorem bc_physical_shifted_trace_conjugate (g d : PSL2) :
    bcPhysicalShiftedTrace (d * g * d⁻¹) = bcPhysicalShiftedTrace g := by
  simp only [bcPhysicalShiftedTrace, physicalLength_conjugate]

/-- Put the physical axial motion back into the original normalized
atlas, with all observed fold words based in that atlas. -/
theorem actual_bc_two_leaf_global_physical_crossing_trace_speed (p : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) (D : DevelopingAtlas (.inl (actualBCTwoLeafTree p))) :
    let t := actualBCTwoLeafTree p
    let vL := addressVertex (.inl t) [false] (by rfl)
    let vR := addressVertex (.inl t) [true] (by rfl)
    let g := foldGenerator D vL * foldGenerator D vR
    let u := foldGenerator D (rootVertex (.inl t))
    let w := foldGenerator D vR
    ∃ P : SL(2, ℝ), physicalAxisTranslation P (physicalLength g) = g ∧
      HasDerivAt (fun s : ℝ => bcPhysicalShiftedTrace
        (u * physicalAxisTranslation P s * w * (physicalAxisTranslation P s)⁻¹))
        (-bcTwoLeafAxialTraceSpeed p) 0 := by
  intro t vL vR g u w
  let v := addressVertex (.inl t) [] (by rfl)
  let x := vertexLambdas (.inl t) v 1
  let y := vertexLambdas (.inl t) v 2
  let B := bcChildFoldSL 2 (-Real.log x)
  let C := bcChildFoldSL 0 (Real.log (x/y))
  obtain ⟨P,hP,hD⟩ := actual_bc_two_leaf_physical_crossing_trace_speed p hp D
  obtain ⟨Q,hQ⟩ := QuotientGroup.mk_surjective (D.chart v)
  change q Q = D.chart v at hQ
  have hTranslate (s : ℝ) : physicalAxisTranslation (Q*P) s =
      D.chart v * physicalAxisTranslation P s * (D.chart v)⁻¹ := by
    change q ((Q*P)*diagonal s*(Q*P)⁻¹) = _ * q (P*diagonal s*P⁻¹) * _
    have h : (Q*P)*diagonal s*(Q*P)⁻¹ = Q*(P*diagonal s*P⁻¹)*Q⁻¹ := by group
    rw [h,map_mul,map_mul,map_inv,hQ]
  change physicalAxisTranslation P (physicalLength g) = (D.chart v)⁻¹ * g * D.chart v at hP
  obtain ⟨hC,_,hB⟩ := actual_bc_two_leaf_fold_matrices p hp D
  change q C = (D.chart v)⁻¹ * u * D.chart v at hC
  change q B = (D.chart v)⁻¹ * w * D.chart v at hB
  refine ⟨Q*P,?_,?_⟩
  · rw [hTranslate,hP]
    group
  · apply hD.congr_of_eventuallyEq
    filter_upwards with s
    rw [hTranslate]
    let T := physicalAxisTranslation P s
    have he : u * (D.chart v * T * (D.chart v)⁻¹) * w *
        (D.chart v * T * (D.chart v)⁻¹)⁻¹ =
        D.chart v * (q C * T * q B * T⁻¹) * (D.chart v)⁻¹ := by
      rw [hC,hB]
      group
    change bcPhysicalShiftedTrace _ = bcPhysicalShiftedTrace (q C * T * q B * T⁻¹)
    rw [he,bc_physical_shifted_trace_conjugate]

end WP.V5.Brownian.BC.FiniteForestGeometry
