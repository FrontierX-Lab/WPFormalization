import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginCuffShearLength
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginIntrinsicLambdaRatios
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The original finite ray and width data have a countable code with one
real coordinate omitted at the anchor of each actual positive or null face. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped MatrixGroups

namespace WP.V5.Brownian.BC

/-- An entry of the relative contact list. The omitted anchor is zero. -/
def actualOriginRelativeContact {k : ℕ} (x : Fin k → ℝ) : Option (Fin k) → ℝ
  | none => 0
  | some j => x j

/-- The three original physical edge shapes are a positive-face chord,
a retained base with a discrete integer wrap, or a retained spoke. -/
abbrev ActualOriginIntrinsicEdgeCode (k : ℕ) :=
  (Option (Fin k) × Option (Fin k)) ⊕ ((Option (Fin k) × Option (Fin k)) × ℤ) ⊕ Unit

/-- The shape of an original edge after its triangle's common factor is removed. -/
def actualOriginIntrinsicEdge {k : ℕ} (E : ActualOriginIntrinsicEdgeCode k)
    (x : Fin k → ℝ) : ℝ :=
  match E with
  | .inl (a,b) =>
    2 * |Real.sin ((actualOriginRelativeContact x b - actualOriginRelativeContact x a) / 2)|
  | .inr (.inl ((a,b),m)) => actualOriginRelativeContact x b - actualOriginRelativeContact x a + m
  | .inr (.inr _) => 1

private theorem actual_origin_relative_contact_differentiable {k : ℕ} (j : Option (Fin k)) :
    Differentiable ℝ (fun x : Fin k → ℝ => actualOriginRelativeContact x j) := by
  cases j with
  | none => exact differentiable_const _
  | some i => exact (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ).differentiable

/-- Every actual intrinsic edge shape is differentiable on its positive domain. -/
theorem actual_origin_intrinsic_edge_differentiableOn {k : ℕ}
    (E : ActualOriginIntrinsicEdgeCode k) :
    DifferentiableOn ℝ (actualOriginIntrinsicEdge E) {x | 0 < actualOriginIntrinsicEdge E x} := by
  intro x hx
  rcases E with ⟨a,b⟩ | ⟨⟨a,b⟩,m⟩ | e
  · let f (y : Fin k → ℝ) :=
      Real.sin ((actualOriginRelativeContact y b - actualOriginRelativeContact y a) / 2)
    have ha := actual_origin_relative_contact_differentiable a x
    have hb := actual_origin_relative_contact_differentiable b x
    have hF : DifferentiableAt ℝ f x := by
      have hc : DifferentiableAt ℝ (fun y =>
          (actualOriginRelativeContact y b - actualOriginRelativeContact y a) * (2 : ℝ)⁻¹) x :=
        (hb.sub ha).mul (differentiableAt_const _)
      simpa only [f,div_eq_mul_inv,Function.comp_def] using Real.differentiableAt_sin.comp x hc
    have hx' : 0 < 2 * |f x| := hx
    have hNe : f x ≠ 0 := by
      intro h
      rw [h,abs_zero,mul_zero] at hx'
      exact lt_irrefl 0 hx'
    have hAbs := (differentiableAt_abs hNe).comp x hF
    exact ((differentiableAt_const _).mul hAbs).differentiableWithinAt
  · have h := (actual_origin_relative_contact_differentiable b x).sub
      (actual_origin_relative_contact_differentiable a x)
    exact (h.add (differentiableAt_const _)).differentiableWithinAt
  · exact differentiableWithinAt_const _

/-- The four oriented edges whose determinant ratios produce an actual crossover. -/
abbrev ActualOriginIntrinsicShearCode (k : ℕ) := Fin 4 → ActualOriginIntrinsicEdgeCode k

/-- The actual logarithmic side ratio in the relative coordinates of its two triangles. -/
def actualOriginIntrinsicShear {k : ℕ} (E : ActualOriginIntrinsicShearCode k) (x : Fin k → ℝ) : ℝ :=
  Real.log (actualOriginIntrinsicEdge (E 0) x) - Real.log (actualOriginIntrinsicEdge (E 1) x) +
    (Real.log (actualOriginIntrinsicEdge (E 2) x) - Real.log (actualOriginIntrinsicEdge (E 3) x))

/-- The physical shear is differentiable wherever its four original edge shapes are positive. -/
theorem actual_origin_intrinsic_shear_differentiableOn {k : ℕ}
    (E : ActualOriginIntrinsicShearCode k) :
    DifferentiableOn ℝ (actualOriginIntrinsicShear E)
      {x | ∀ j, 0 < actualOriginIntrinsicEdge (E j) x} := by
  intro x hx
  have h j : 0 < actualOriginIntrinsicEdge (E j) x := hx j
  have hLog (j : Fin 4) : DifferentiableWithinAt ℝ
      (fun y => Real.log (actualOriginIntrinsicEdge (E j) y))
      {y | ∀ l, 0 < actualOriginIntrinsicEdge (E l) y} x := by
    apply (Real.differentiableAt_log (h j).ne').comp_differentiableWithinAt
    exact (actual_origin_intrinsic_edge_differentiableOn (E j) x (h j)).mono (fun _ hy => hy j)
  exact ((hLog 0).sub (hLog 1)).add ((hLog 2).sub (hLog 3))

/-- The discrete shape code for a finite actual deck route, with oriented
cyclic frame turns on both ends of every physical crossover. -/
abbrev ActualOriginIntrinsicRouteCode (k : ℕ) :=
  List (Fin 3 × ActualOriginIntrinsicShearCode k × Fin 3)

/-- Genuine original deck route codes form a countable space. -/
theorem actual_origin_intrinsic_route_code_countable (k : ℕ) :
    Countable (ActualOriginIntrinsicRouteCode k) :=
  inferInstance

/-- The finite original shear readout as a matrix word in its relative shape parameters. -/
def actualOriginIntrinsicRoute {k : ℕ} (W : ActualOriginIntrinsicRouteCode k)
    (x : Fin k → ℝ) : SL(2, ℝ) :=
  (W.map fun w => actualOriginPhysicalSideWord (w.1,actualOriginIntrinsicShear w.2.1 x,w.2.2)).prod

/-- The original shape route has differentiable matrix entries wherever
all actual physical sides used by that route have positive shape. -/
theorem actual_origin_intrinsic_route_entries_differentiableOn {k : ℕ}
    (W : ActualOriginIntrinsicRouteCode k) (i j : Fin 2) :
    DifferentiableOn ℝ (fun x => actualOriginIntrinsicRoute W x i j)
      {x | ∀ w ∈ W, ∀ l, 0 < actualOriginIntrinsicEdge (w.2.1 l) x} := by
  let E (x : Fin k → ℝ) (l : Fin W.length) := actualOriginIntrinsicShear (W[(l : ℕ)]).2.1 x
  let C : List (Fin 3 × Fin W.length × Fin 3) :=
    List.ofFn fun l => (W[(l : ℕ)].1,l,W[(l : ℕ)].2.2)
  have hShape : (fun x => actualOriginIntrinsicRoute W x i j) =
      (fun x => actualOriginIndexedPhysicalSideWord C (E x) i j) := by
    funext x
    let f (w : Fin 3 × ActualOriginIntrinsicShearCode k × Fin 3) :=
      actualOriginPhysicalSideWord (w.1,actualOriginIntrinsicShear w.2.1 x,w.2.2)
    have hf : C.map (fun w => actualOriginPhysicalSideWord (w.1,E x w.2.1,w.2.2)) = W.map f := by
      simpa only [C,List.map_ofFn,E,f,Function.comp_def] using (List.ofFn_getElem_eq_map W f)
    unfold actualOriginIntrinsicRoute actualOriginIndexedPhysicalSideWord
    rw [hf]
  rw [hShape]
  intro x hx
  have hE : DifferentiableWithinAt ℝ E
      {x | ∀ w ∈ W, ∀ l, 0 < actualOriginIntrinsicEdge (w.2.1 l) x} x := by
    apply differentiableWithinAt_pi.mpr
    intro l
    have hl : W[(l : ℕ)] ∈ W := List.getElem_mem l.isLt
    exact (actual_origin_intrinsic_shear_differentiableOn W[(l : ℕ)].2.1 x (hx _ hl)).mono
      (fun _ hy => hy _ hl)
  have h := actual_origin_indexed_physical_side_word_entries_analytic C i j (E x) (Set.mem_univ _)
  exact h.differentiableAt.comp_differentiableWithinAt x hE

end WP.V5.Brownian.BC
