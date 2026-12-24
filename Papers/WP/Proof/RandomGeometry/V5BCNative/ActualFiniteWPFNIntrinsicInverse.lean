import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPFNIntrinsicContraction
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNIntrinsicInverse
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPOriginalRootValences

/-! The genuine cuff contractions make the original finite shape's
centered Fenchel–Nielsen differential invertible at its generic points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups BigOperators
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements
open WP.V5.Brownian.BC.Geometry
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot FiniteForestCoding OpeningHead

local notation "Flat(" s ")" => ((Fin 2 × Fin (BinaryTree.numNodes s)) → ℝ)

/-- Flatten the original ordered pairs of intrinsic cubic coordinates. -/
def actualFiniteWPLogPairFlat (s : Shape) : Coordinates s ≃L[ℝ] Flat(s) where
  toFun z p := if p.1 = 0 then (z p.2).1 else (z p.2).2
  invFun a j := (a (0,j),a (1,j))
  left_inv z := funext fun j => by simp
  right_inv a := funext fun p => by
    obtain ⟨k,j⟩ := p
    fin_cases k <;> simp
  map_add' z w := funext fun p => by
    cases p with
    | mk k j => fin_cases k <;> simp
  map_smul' r z := funext fun p => by
    cases p with
    | mk k j => fin_cases k <;> simp
  continuous_toFun := continuous_pi fun p => by
    by_cases h : p.1 = 0
    · simpa only [ite_eq_left h] using (continuous_apply p.2).fst
    · simpa only [ite_eq_right h] using (continuous_apply p.2).snd
  continuous_invFun := continuous_pi fun j =>
    (continuous_apply (0,j)).prodMk (continuous_apply (1,j))

/-- The fixed physical cubic pairing, in the exact flat coordinate order. -/
theorem actual_finite_wp_log_pair_flat_bilin (s : Shape) (x y : Coordinates s) :
    (actualOriginLogLambdaMatrix (Fin s.numNodes)).toBilin'
      (actualFiniteWPLogPairFlat s x) (actualFiniteWPLogPairFlat s y) =
      ∑ i : Fin s.numNodes, -2 * ((x i).1 * (y i).2 - (x i).2 * (y i).1) := by
  rw [Matrix.toBilin'_apply,Fintype.sum_prod_type_right]
  let X := actualFiniteWPLogPairFlat s x
  let Y := actualFiniteWPLogPairFlat s y
  let M := actualOriginLogLambdaMatrix (Fin s.numNodes)
  have hInner (k : Fin 2) (i : Fin s.numNodes) :
      (∑ p, X (k,i) * M (k,i) p * Y p) =
      ∑ l : Fin 2, X (k,i) * (!![0,-2;2,0] : Matrix (Fin 2) (Fin 2) ℝ) k l * Y (l,i) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro l _
    simp [M,actualOriginLogLambdaMatrix,Matrix.blockDiagonal_apply,mul_ite,ite_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.sum_univ_two]
  change (∑ p, X (0,i) * M (0,i) p * Y p) + (∑ p, X (1,i) * M (1,i) p * Y p) = _
  rw [hInner,hInner,Fin.sum_univ_two,Fin.sum_univ_two]
  change X (0,i) * 0 * Y (0,i) + X (0,i) * (-2) * Y (1,i) +
    (X (1,i) * 2 * Y (0,i) + X (1,i) * 0 * Y (1,i)) = _
  rw [show X (0,i) = (x i).1 from rfl,show X (1,i) = (x i).2 from rfl,
    show Y (0,i) = (y i).1 from rfl,show Y (1,i) = (y i).2 from rfl]
  ring

private theorem actual_finite_fn_num_cuffs (s : Shape) :
    pantsDimension 0 (s.numLeaves + 2) = s.numNodes := by
  have h : s.numLeaves = s.numNodes + 1 := by
    induction s with
    | nil => rfl
    | node a l r hl hr => simp only [BinaryTree.numLeaves,BinaryTree.numNodes,hl,hr]; omega
  simp only [pantsDimension]
  omega

set_option maxHeartbeats 1400000 in
-- The signed original cuff contractions determine the inverse on both FN slot families.
/-- A strictly differentiable original marked FN readout is locally
invertible when supplied with its exact physical cuff contractions. -/
theorem exists_actual_finite_wp_fn_local_inverse_of_contractions
    (s : Shape) (f : Coordinates s → FNCoordinateSpace 0 (s.numLeaves + 2))
    (Z : Coordinates s) (B : Coordinates s →L[ℝ] FNCoordinateSpace 0 (s.numLeaves + 2))
    (hB : HasStrictFDerivAt f B Z)
    (hC : ∀ i : Fin (pantsDimension 0 (s.numLeaves + 2)),
      ∃ (U : Coordinates s) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧ B U = (0,Pi.single i 1) ∧
        ∀ v : Coordinates s, (∑ j : Fin s.numNodes,
          -2 * ((U j).1 * (v j).2 - (U j).2 * (v j).1)) = -ε * (B v).1 i) :
    let E := actualFiniteWPLogPairFlat s
    let I := Fin (pantsDimension 0 (s.numLeaves + 2))
    ∃ (H : OpenPartialHomeomorph Flat(s) (FNCoordinateSpace 0 (s.numLeaves + 2)))
      (G : Flat(s) ≃L[ℝ] FNCoordinateSpace 0 (s.numLeaves + 2))
      (V : I → Flat(s)) (ε : I → ℝ),
      (H : Flat(s) → FNCoordinateSpace 0 (s.numLeaves + 2)) = f ∘ E.symm ∧
      E Z ∈ H.source ∧ f Z ∈ H.target ∧
      HasStrictFDerivAt H (G : Flat(s) →L[ℝ] FNCoordinateSpace 0 (s.numLeaves + 2)) (E Z) ∧
      HasStrictFDerivAt H.symm
        (G.symm : FNCoordinateSpace 0 (s.numLeaves + 2) →L[ℝ] Flat(s)) (f Z) ∧
      (∀ i, (ε i = 1 ∨ ε i = -1) ∧ G (V i) = (0,Pi.single i 1)) ∧
      ∀ i v, (actualOriginLogLambdaMatrix (Fin s.numNodes)).toBilin' (V i) v =
        -ε i * (G v).1 i := by
  intro E I
  classical
  let A := B.comp (E.symm : Flat(s) →L[ℝ] Coordinates s)
  have hA : HasStrictFDerivAt (f ∘ E.symm) A (E Z) := by
    have hAt : HasStrictFDerivAt f B (E.symm (E Z)) := by
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact hB
    exact hAt.comp (E Z) (E.symm : Flat(s) →L[ℝ] Coordinates s).hasStrictFDerivAt
  choose U ε hε hTw hPair using hC
  let W (i : I) : Flat(s) := E (U i)
  let V : (I → ℝ) →ₗ[ℝ] Flat(s) :=
    { toFun := fun a => ∑ i, a i • W i
      map_add' := fun a b => by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
      map_smul' := fun c a => by
        simp only [RingHom.id_apply,Pi.smul_apply,smul_smul,Finset.smul_sum,smul_eq_mul] }
  have hAV (i : I) : A (W i) = (0,Pi.single i 1) := by
    change B (E.symm (E (U i))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hTw i
  have hPair' (i : I) (v : Flat(s)) :
      (actualOriginLogLambdaMatrix (Fin s.numNodes)).toBilin' (W i) v = -ε i * (A v).1 i := by
    have he := actual_finite_wp_log_pair_flat_bilin s (U i) (E.symm v)
    rw [show actualFiniteWPLogPairFlat s (E.symm v) = v from E.apply_symm_apply v] at he
    exact he.trans (hPair i (E.symm v))
  have hSign (i : I) : (-ε i) ^ 2 = 1 := by rcases hε i with he | he <;> rw [he] <;> norm_num
  have hAll (a : I → ℝ) (v : Flat(s)) :
      (actualOriginLogLambdaMatrix (Fin s.numNodes)).toBilin' (V a) v =
        ∑ j, (-ε j * a j) * (A v).1 j := by
    change (actualOriginLogLambdaMatrix (Fin s.numNodes)).toBilin' (∑ i, a i • W i) v = _
    rw [map_sum]
    simp only [LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,hPair']
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hV (a : I → ℝ) : A (V a) = (0,a) := by
    change A (∑ i, a i • W i) = _
    simp only [map_sum,map_smul,hAV,Prod.smul_mk,smul_zero]
    apply Prod.ext
    · change (LinearMap.fst ℝ (I → ℝ) (I → ℝ)) (∑ i, (0,a i • Pi.single i 1)) = _
      rw [map_sum]
      simp
    · funext i
      change (LinearMap.snd ℝ (I → ℝ) (I → ℝ) (∑ j, (0,a j • Pi.single j 1))) i = _
      rw [map_sum]
      simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,I]
  have hCard : Fintype.card (Fin s.numNodes) = Fintype.card I := by
    simp only [I,Fintype.card_fin,actual_finite_fn_num_cuffs]
  obtain ⟨H,G,hH,hSrc,hTgt,hG,hInv⟩ := exists_actual_origin_log_ratio_fn_local_inverse
    hCard (f ∘ E.symm) (E Z) A hA V (fun i => -ε i) hSign hAll
    (fun a => congrArg Prod.fst (hV a)) (fun a => congrArg Prod.snd (hV a))
  rw [Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply] at hTgt hInv
  have hD : HasStrictFDerivAt H
      (G : Flat(s) →L[ℝ] FNCoordinateSpace 0 (s.numLeaves + 2)) (E Z) := by
    rw [hH,hG]
    exact hA
  refine ⟨H,G,W,ε,hH,hSrc,hTgt,hD,hInv,fun i => ⟨hε i,?_⟩,?_⟩
  · change (G : Flat(s) →L[ℝ] FNCoordinateSpace 0 (s.numLeaves + 2)) (W i) = _
    rw [hG]
    exact hAV i
  · intro i v
    change _ = -ε i * ((G : Flat(s) →L[ℝ] FNCoordinateSpace 0 (s.numLeaves + 2)) v).1 i
    rw [hG]
    exact hPair' i v


variable {s : Shape} {x : Coordinates s} (hx : StrictAdmissible 0 s x)
  (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)

local notation "S" => R.val.cusps
local notation "I" => Fin (pantsDimension 0 (s.numLeaves + 2))

set_option maxHeartbeats 1450000 in
-- The rigid physical cuff and marked twist equations are transported in all original cubic slots.
/-- The same genuine centered marked FN readout has a locally invertible
strict differential and the physical signed length contractions. -/
theorem exists_actual_finite_wp_centered_fn_local_inverse_of_valences
    (hN : 2 ≤ s.numLeaves)
    (h : ActualOriginExactFanValences S (Fin.last (s.numLeaves + 1)))
    (hf : let _ := (S).discrete; let _ := (S).free; OrbitSurface.area (S).lift.group univ ≠ ⊤)
    (hArea : let _ := (S).discrete; let _ := (S).free;
      (OrbitSurface.area (S).lift.group univ).toReal =
        2 * Real.pi * (((s.numLeaves + 2 : ℕ) : ℝ) - 2))
    {D : ReferencePants (openingOldReference R.val) (S).peripheral 0}
    (C : ClassicalFNCoordinates D) :
    let Z := bcFiniteForestLogLambdaRatios s x
    let E := actualFiniteWPLogPairFlat s
    ∃ (F : ClassicalFNCoordinates D) (f : Coordinates s → FNCoordinateSpace 0 (s.numLeaves + 2))
      (H : OpenPartialHomeomorph Flat(s) (FNCoordinateSpace 0 (s.numLeaves + 2)))
      (G : Flat(s) ≃L[ℝ] FNCoordinateSpace 0 (s.numLeaves + 2))
      (V : I → Flat(s)) (ε : I → ℝ),
      markedFNMeasure F = markedFNMeasure C ∧
      (∀ (y : Coordinates s) (hy : StrictAdmissible 0 s y)
        (T : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩),
        (F.chart (toMarkedClass
          (actualFiniteCommonShapeNativeMarkedRepresentation hx hy R T))).val =
          f (bcFiniteForestLogLambdaRatios s y)) ∧
      (H : Flat(s) → FNCoordinateSpace 0 (s.numLeaves + 2)) = f ∘ E.symm ∧
      E Z ∈ H.source ∧ f Z ∈ H.target ∧
      HasStrictFDerivAt H (G : Flat(s) →L[ℝ] FNCoordinateSpace 0 (s.numLeaves + 2)) (E Z) ∧
      HasStrictFDerivAt H.symm
        (G.symm : FNCoordinateSpace 0 (s.numLeaves + 2) →L[ℝ] Flat(s)) (f Z) ∧
      (∀ i, (ε i = 1 ∨ ε i = -1) ∧ G (V i) = (0,Pi.single i 1)) ∧
      ∀ i v, (actualOriginLogLambdaMatrix (Fin s.numNodes)).toBilin' (V i) v =
        -ε i * (G v).1 i := by
  intro Z E
  classical
  obtain ⟨F,w,r,hμ,hChart⟩ := actual_finite_common_shape_native_centered_fn_readout hx R C
  let f := actualFiniteShapeCenteredFN w r
  let B := fderiv ℝ f Z
  have hB : HasStrictFDerivAt f B Z := (hChart x hx R).2
  have hRead (y : Coordinates s) (hy : StrictAdmissible 0 s y)
      (T : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩) :
      (F.chart (toMarkedClass (actualFiniteCommonShapeNativeMarkedRepresentation hx hy R T))).val =
        f (bcFiniteForestLogLambdaRatios s y) := (hChart y hy T).1
  have hC (i : I) :=
    actual_finite_wp_intrinsic_fn_cuff_contraction_of_valences hx R hN h hf hArea F f hRead hB i
  obtain ⟨H,G,V,ε,hH,hSrc,hTgt,hD,hInv,hTw,hPair⟩ :=
    exists_actual_finite_wp_fn_local_inverse_of_contractions s f Z B hB hC
  exact ⟨F,f,H,G,V,ε,hμ,hRead,hH,hSrc,hTgt,hD,hInv,hTw,hPair⟩

/-- The local marked FN inverse on the generic labelled original locus. -/
theorem exists_actual_finite_wp_centered_fn_local_inverse
    (hN : 2 ≤ s.numLeaves) (h : ActualOriginGenericLabelledGeometry S)
    (hf : let _ := (S).discrete; let _ := (S).free; OrbitSurface.area (S).lift.group univ ≠ ⊤)
    (hArea : let _ := (S).discrete; let _ := (S).free;
      (OrbitSurface.area (S).lift.group univ).toReal =
        2 * Real.pi * (((s.numLeaves + 2 : ℕ) : ℝ) - 2))
    {D : ReferencePants (openingOldReference R.val) (S).peripheral 0}
    (C : ClassicalFNCoordinates D) :
    let Z := bcFiniteForestLogLambdaRatios s x
    let E := actualFiniteWPLogPairFlat s
    ∃ (F : ClassicalFNCoordinates D) (f : Coordinates s → FNCoordinateSpace 0 (s.numLeaves + 2))
      (H : OpenPartialHomeomorph Flat(s) (FNCoordinateSpace 0 (s.numLeaves + 2)))
      (G : Flat(s) ≃L[ℝ] FNCoordinateSpace 0 (s.numLeaves + 2))
      (V : I → Flat(s)) (ε : I → ℝ),
      markedFNMeasure F = markedFNMeasure C ∧
      (∀ (y : Coordinates s) (hy : StrictAdmissible 0 s y)
        (T : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩),
        (F.chart (toMarkedClass
          (actualFiniteCommonShapeNativeMarkedRepresentation hx hy R T))).val =
          f (bcFiniteForestLogLambdaRatios s y)) ∧
      (H : Flat(s) → FNCoordinateSpace 0 (s.numLeaves + 2)) = f ∘ E.symm ∧
      E Z ∈ H.source ∧ f Z ∈ H.target ∧
      HasStrictFDerivAt H (G : Flat(s) →L[ℝ] FNCoordinateSpace 0 (s.numLeaves + 2)) (E Z) ∧
      HasStrictFDerivAt H.symm
        (G.symm : FNCoordinateSpace 0 (s.numLeaves + 2) →L[ℝ] Flat(s)) (f Z) ∧
      (∀ i, (ε i = 1 ∨ ε i = -1) ∧ G (V i) = (0,Pi.single i 1)) ∧
      ∀ i v, (actualOriginLogLambdaMatrix (Fin s.numNodes)).toBilin' (V i) v =
        -ε i * (G v).1 i :=
  exists_actual_finite_wp_centered_fn_local_inverse_of_valences hx R hN
    (actual_origin_generic_labelled_fan_exact_valences S _ h) hf hArea C

/-- The local marked FN inverse exists at every original strict finite shape
with at least two leaves, using only its actual distinguished origin. -/
theorem exists_actual_finite_wp_centered_fn_local_inverse_at_strict_shape
    (hN : 2 ≤ s.numLeaves)
    {D : ReferencePants (openingOldReference R.val) (S).peripheral 0}
    (C : ClassicalFNCoordinates D) :
    let Z := bcFiniteForestLogLambdaRatios s x
    let E := actualFiniteWPLogPairFlat s
    ∃ (F : ClassicalFNCoordinates D) (f : Coordinates s → FNCoordinateSpace 0 (s.numLeaves + 2))
      (H : OpenPartialHomeomorph Flat(s) (FNCoordinateSpace 0 (s.numLeaves + 2)))
      (G : Flat(s) ≃L[ℝ] FNCoordinateSpace 0 (s.numLeaves + 2))
      (V : I → Flat(s)) (ε : I → ℝ),
      markedFNMeasure F = markedFNMeasure C ∧
      (∀ (y : Coordinates s) (hy : StrictAdmissible 0 s y)
        (T : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩),
        (F.chart (toMarkedClass
          (actualFiniteCommonShapeNativeMarkedRepresentation hx hy R T))).val =
          f (bcFiniteForestLogLambdaRatios s y)) ∧
      (H : Flat(s) → FNCoordinateSpace 0 (s.numLeaves + 2)) = f ∘ E.symm ∧
      E Z ∈ H.source ∧ f Z ∈ H.target ∧
      HasStrictFDerivAt H (G : Flat(s) →L[ℝ] FNCoordinateSpace 0 (s.numLeaves + 2)) (E Z) ∧
      HasStrictFDerivAt H.symm
        (G.symm : FNCoordinateSpace 0 (s.numLeaves + 2) →L[ℝ] Flat(s)) (f Z) ∧
      (∀ i, (ε i = 1 ∨ ε i = -1) ∧ G (V i) = (0,Pi.single i 1)) ∧
      ∀ i v, (actualOriginLogLambdaMatrix (Fin s.numNodes)).toBilin' (V i) v =
        -ε i * (G v).1 i := by
  obtain ⟨hf,hArea⟩ := actual_finite_wp_labelled_lift_cofinite ⟨s, x⟩ R.val
  exact exists_actual_finite_wp_centered_fn_local_inverse_of_valences hx R hN
    (actual_finite_wp_origin_fan_exact_valences ⟨⟨s, x⟩, hx⟩ R.val hN) hf hArea C

end WP.V5.Brownian.BC.FiniteForestGeometry
