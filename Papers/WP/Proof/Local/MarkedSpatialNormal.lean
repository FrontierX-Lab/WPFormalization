import Papers.WP.Proof.Local.MarkedSpatialMoments

/-! A quantitative Gaussian approximation for the actual joint angular
labels, for finite path families on an arbitrary complete marked word. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

def MarkedSpatialShape.sites : MarkedSpatialShape → List ℕ → List (List ℕ × (ℕ × ℕ))
  | .node m q, a =>
      (a,m) :: (List.ofFn (fun i => (q i).sites (a ++ [i.val]))).flatten

theorem MarkedSpatialShape.sites_marks (s : MarkedSpatialShape) (a : List ℕ) :
    (s.sites a).map Prod.snd = s.code := by
  induction s generalizing a with
  | node m q ih =>
    simp only [sites,List.map_cons,List.map_flatten,List.map_ofFn,Function.comp_def,
      ih,code,ordinaryJoinMarkedWord]

theorem MarkedSpatialShape.site_positive (s : MarkedSpatialShape) (a : List ℕ)
    (hs : originalOrdinaryMarkedWordLaw {s.code} ≠ 0) (i : Fin (s.sites a).length) :
    ordinaryMarkedOffspringWeight ((s.sites a).get i).2 ≠ 0 := by
  rw [originalOrdinaryMarkedWordLaw_atom _ s.complete] at hs
  intro he
  apply hs
  rw [List.prod_eq_zero_iff]
  have ht := List.mem_map_of_mem (f := Prod.snd) (List.get_mem (s.sites a) i)
  rw [s.sites_marks] at ht
  exact List.mem_map.mpr ⟨_,ht,he⟩

variable {J : Type} [Fintype J]

def markedSiteLaw (b : J → ℝ) (p : J → List ℕ) (z : List ℕ × (ℕ × ℕ)) : Measure ℝ :=
  markedEdgeLaw b p z.1 z.2

theorem MarkedSpatialShape.mean_as_product (s : MarkedSpatialShape) (b : J → ℝ)
    (p : J → List ℕ) (a : List ℕ) :
    s.mean (markedPathTest b p) a =
      ((s.sites a).map (fun z => charFun (markedSiteLaw b p z) 1)).prod := by
  induction s generalizing a with
  | node m q ih =>
    rw [mean,sites,List.map_cons,List.prod_cons,List.map_flatten,List.prod_flatten]
    simp only [List.map_ofFn,Function.comp_def,List.prod_ofFn,ih]
    rw [markedSiteLaw,markedEdge_characteristic]

theorem MarkedSpatialShape.mean_as_fin_product (s : MarkedSpatialShape) (b : J → ℝ)
    (p : J → List ℕ) (a : List ℕ) :
    s.mean (markedPathTest b p) a =
      ∏ i : Fin (s.sites a).length, charFun (markedSiteLaw b p ((s.sites a).get i)) 1 := by
  rw [s.mean_as_product,← List.prod_ofFn]
  congr 1
  conv_lhs => rw [← List.ofFn_get (s.sites a),List.map_ofFn]
  rfl

theorem MarkedSpatialShape.normal_error (s : MarkedSpatialShape)
    (hs : originalOrdinaryMarkedWordLaw {s.code} ≠ 0) (b : J → ℝ)
    (p : J → List ℕ) (a : List ℕ) :
    let μ (i : Fin (s.sites a).length) := markedSiteLaw b p ((s.sites a).get i)
    let v (i : Fin (s.sites a).length) := (∫ x, x^2 ∂μ i) / 2
    ‖s.mean (markedPathTest b p) a - (Real.exp (-∑ i, v i) : ℂ)‖ ≤
      ∑ i, ((∫ x, |x|^3 ∂μ i)/2 + (v i)^2) := by
  intro μ v
  let : ∀ i, IsProbabilityMeasure (μ i) := fun i =>
    markedEdge_probability b p _ _ (s.site_positive a hs i)
  rw [s.mean_as_fin_product]
  exact centeredCharFun_product_normal_error Finset.univ μ
    (fun i _ => markedEdge_third b p _ _ (s.site_positive a hs i))
    (fun i _ => markedEdge_center b p _ _ (s.site_positive a hs i))

/-- Unconditional bound on the integral restricted to a marked word at
a fixed physical size. A word of mass zero contributes zero on both sides. -/
theorem MarkedSpatialShape.leaf_normal_error (s : MarkedSpatialShape)
    (m : ℕ) (b : J → ℝ) (p : J → List ℕ) :
    let μ (i : Fin (s.sites []).length) := markedSiteLaw b p ((s.sites []).get i)
    let v (i : Fin (s.sites []).length) := (∫ x, x^2 ∂μ i) / 2
    let E := {t | ordinaryMarkedWordReadout t = s.code}
    let w := (ChildLaw.conditionedChild m).real E
    ‖(∫ t in E, Complex.exp (Complex.I * (pathLinearCombination b p t : ℂ))
        ∂ChildLaw.conditionedChild m) - w • (Real.exp (-∑ i, v i) : ℂ)‖ ≤
      w * ∑ i, ((∫ x, |x|^3 ∂μ i)/2 + (v i)^2) := by
  intro μ v E w
  rw [s.characteristic_integral]
  by_cases hs : originalOrdinaryMarkedWordLaw {s.code} = 0
  · obtain ⟨c,hc⟩ := s.leaf_slice m
    have hw : w = 0 := by
      unfold w E
      rw [measureReal_def,← Measure.restrict_apply_univ,hc,Measure.smul_apply,
        markedTreeMass_univ,hs,smul_zero,ENNReal.toReal_zero]
    dsimp only [w,E] at hw ⊢
    simp only [hw,zero_smul,sub_self,norm_zero,zero_mul,le_refl]
  · have hw : 0 ≤ w := measureReal_nonneg
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (s.normal_error hs b p []) hw

end WP.V5.Brownian.BC.OrdinaryOffspring
