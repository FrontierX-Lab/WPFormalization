import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginShapeFNReadout
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! The original finite route-word readout is continuously differentiable
at every point where the selected physical edges and trace samples are valid. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups
open Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements

namespace WP.V5.Brownian.BC

private theorem actual_origin_relative_contact_contDiffAt {k : ℕ} (j : Option (Fin k))
    (x : Fin k → ℝ) : ContDiffAt ℝ 1 (fun y => actualOriginRelativeContact y j) x := by
  cases j with
  | none => exact contDiffAt_const
  | some i => exact (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt

private theorem actual_origin_intrinsic_edge_contDiffAt {k : ℕ}
    (E : ActualOriginIntrinsicEdgeCode k) (x : Fin k → ℝ)
    (hx : 0 < actualOriginIntrinsicEdge E x) : ContDiffAt ℝ 1 (actualOriginIntrinsicEdge E) x := by
  rcases E with ⟨a,b⟩ | ⟨⟨a,b⟩,m⟩ | e
  · let f (y : Fin k → ℝ) :=
      Real.sin ((actualOriginRelativeContact y b - actualOriginRelativeContact y a) / 2)
    have ha := actual_origin_relative_contact_contDiffAt a x
    have hb := actual_origin_relative_contact_contDiffAt b x
    have hF : ContDiffAt ℝ 1 f x :=
      Real.contDiff_sin.contDiffAt.comp x ((hb.sub ha).div_const 2)
    have hx' : 0 < 2 * |f x| := hx
    have hNe : f x ≠ 0 := by
      intro h
      rw [h,abs_zero,mul_zero] at hx'
      exact lt_irrefl 0 hx'
    exact contDiffAt_const.mul ((contDiffAt_abs hNe).comp x hF)
  · exact ((actual_origin_relative_contact_contDiffAt b x).sub
      (actual_origin_relative_contact_contDiffAt a x)).add contDiffAt_const
  · exact contDiffAt_const

private theorem actual_origin_intrinsic_shear_contDiffAt {k : ℕ}
    (E : ActualOriginIntrinsicShearCode k) (x : Fin k → ℝ)
    (hx : ∀ j, 0 < actualOriginIntrinsicEdge (E j) x) :
    ContDiffAt ℝ 1 (actualOriginIntrinsicShear E) x := by
  have hLog (j : Fin 4) :
      ContDiffAt ℝ 1 (fun y => Real.log (actualOriginIntrinsicEdge (E j) y)) x :=
    (Real.contDiffAt_log.mpr (hx j).ne').comp x
      (actual_origin_intrinsic_edge_contDiffAt (E j) x (hx j))
  exact ((hLog 0).sub (hLog 1)).add ((hLog 2).sub (hLog 3))

/-- The actual marked route as a finite product of physical crossover
matrices has continuously differentiable entries on the valid shape branch. -/
theorem actual_origin_intrinsic_route_entries_contDiffAt {k : ℕ}
    (W : ActualOriginIntrinsicRouteCode k) (i j : Fin 2) (x : Fin k → ℝ)
    (hx : ∀ w ∈ W, ∀ l, 0 < actualOriginIntrinsicEdge (w.2.1 l) x) :
    ContDiffAt ℝ 1 (fun y => actualOriginIntrinsicRoute W y i j) x := by
  let E (y : Fin k → ℝ) (l : Fin W.length) := actualOriginIntrinsicShear (W[(l : ℕ)]).2.1 y
  let C : List (Fin 3 × Fin W.length × Fin 3) :=
    List.ofFn fun l => (W[(l : ℕ)].1,l,W[(l : ℕ)].2.2)
  have hShape : (fun y => actualOriginIntrinsicRoute W y i j) =
      (fun y => actualOriginIndexedPhysicalSideWord C (E y) i j) := by
    funext y
    let f (w : Fin 3 × ActualOriginIntrinsicShearCode k × Fin 3) :=
      actualOriginPhysicalSideWord (w.1,actualOriginIntrinsicShear w.2.1 y,w.2.2)
    have hf : C.map (fun w => actualOriginPhysicalSideWord (w.1,E y w.2.1,w.2.2)) = W.map f := by
      simpa only [C,List.map_ofFn,E,f,Function.comp_def] using (List.ofFn_getElem_eq_map W f)
    unfold actualOriginIntrinsicRoute actualOriginIndexedPhysicalSideWord
    rw [hf]
  rw [hShape]
  have hE : ContDiffAt ℝ 1 E x := by
    apply contDiffAt_pi.mpr
    intro l
    exact actual_origin_intrinsic_shear_contDiffAt _ x (hx _ (List.getElem_mem l.isLt))
  have h := actual_origin_indexed_physical_side_word_entries_analytic C i j (E x) (Set.mem_univ _)
  exact h.contDiffAt.comp x hE

private theorem actual_origin_intrinsic_absolute_trace_contDiffAt {k : ℕ}
    (W : ActualOriginIntrinsicRouteCode k) (x : Fin k → ℝ)
    (hx : x ∈ actualOriginShapeFNTraceDomain W) :
    ContDiffAt ℝ 1 (actualOriginIntrinsicAbsoluteTrace W) x := by
  have hNe : Matrix.trace (actualOriginIntrinsicRoute W x).val ≠ 0 := by
    intro h
    have ht := hx.2
    rw [actualOriginIntrinsicAbsoluteTrace,h,abs_zero] at ht
    norm_num at ht
  have he : (fun y => Matrix.trace (actualOriginIntrinsicRoute W y).val) =
      (fun y => actualOriginIntrinsicRoute W y 0 0 + actualOriginIntrinsicRoute W y 1 1) :=
    funext fun y => Matrix.trace_fin_two (actualOriginIntrinsicRoute W y).val
  have hTrace : ContDiffAt ℝ 1 (fun y => Matrix.trace (actualOriginIntrinsicRoute W y).val) x := by
    rw [he]
    exact (actual_origin_intrinsic_route_entries_contDiffAt W 0 0 x hx.1).add
      (actual_origin_intrinsic_route_entries_contDiffAt W 1 1 x hx.1)
  exact (contDiffAt_abs hNe).comp x hTrace

private theorem actual_origin_intrinsic_cuff_length_contDiffAt {k : ℕ}
    (W : ActualOriginIntrinsicRouteCode k) (x : Fin k → ℝ)
    (hx : x ∈ actualOriginShapeFNTraceDomain W) :
    ContDiffAt ℝ 1 (actualOriginIntrinsicCuffLength W) x := by
  have hd : actualOriginIntrinsicAbsoluteTrace W x / 2 ∈ Ioi (1 : ℝ) := by
    have ht := hx.2
    change 1 < actualOriginIntrinsicAbsoluteTrace W x / 2
    linarith
  let f (y : Fin k → ℝ) := actualOriginIntrinsicAbsoluteTrace W y / 2
  have hF : ContDiffAt ℝ 1 f x :=
    (actual_origin_intrinsic_absolute_trace_contDiffAt W x hx).div_const 2
  have hA : ContDiffAt ℝ 1 (Real.arcosh ∘ f) x :=
    (Real.contDiffAt_arcosh (n := 1) hd).comp x hF
  change ContDiffAt ℝ 1 (fun y => 2 * (Real.arcosh ∘ f) y) x
  exact contDiffAt_const.mul hA

/-- The same centered length and twist coordinates used in the marked
source have a continuously differentiable actual route-word readout. -/
theorem actual_origin_intrinsic_shape_fn_contDiffAt {g n k : ℕ}
    (W : ActualOriginShapeFNCode g n k) (r : Fin (pantsDimension g n) → ℝ) (hr : ∀ j, 0 < r j)
    (x : Fin k → ℝ) (hx : x ∈ actualOriginIntrinsicShapeFNDomain W r) :
    ContDiffAt ℝ 1 (actualOriginIntrinsicShapeFN W r) x := by
  have hLen j := actual_origin_intrinsic_cuff_length_contDiffAt (W j 0) x ((hx j).1 0)
  apply ContDiffAt.prodMk (contDiffAt_pi.mpr hLen)
  apply contDiffAt_pi.mpr
  intro j
  let L := actualOriginIntrinsicCuffLength (W j 0)
  let E (y : Fin k → ℝ) := Real.exp (r j * L y)
  let F (y : Fin k → ℝ) := Real.exp (-(r j * L y))
  let T (l : Fin 4) := actualOriginIntrinsicAbsoluteTrace (W j l)
  have hT l := actual_origin_intrinsic_absolute_trace_contDiffAt (W j l) x ((hx j).1 l)
  have hE : ContDiffAt ℝ 1 E x := Real.contDiff_exp.contDiffAt.comp x
    (contDiffAt_const.mul (hLen j))
  have hF : ContDiffAt ℝ 1 F x := Real.contDiff_exp.contDiffAt.comp x
    ((contDiffAt_const.mul (hLen j)).neg)
  have hNe : E x + F x - 2 ≠ 0 ∧ E x - F x ≠ 0 :=
    actual_origin_exp_separated_samples (r j * L x) (mul_pos (hr j) (hx j).2.1)
  let S (y : Fin k → ℝ) := (T 3 y + T 1 y - 2 * T 2 y) / (E y + F y - 2)
  let D (y : Fin k → ℝ) := (T 3 y - T 1 y) / (E y - F y)
  have hS : ContDiffAt ℝ 1 S x :=
    (((hT 3).add (hT 1)).sub (contDiffAt_const.mul (hT 2))).div
      ((hE.add hF).sub contDiffAt_const) hNe.1
  have hD : ContDiffAt ℝ 1 D x := ((hT 3).sub (hT 1)).div (hE.sub hF) hNe.2
  have hA₀ : 0 < (S x + D x) / 2 := (hx j).2.2.1
  have hB₀ : 0 < (S x - D x) / 2 := (hx j).2.2.2
  have hRatio := ((hS.sub hD).div_const 2).div ((hS.add hD).div_const 2) hA₀.ne'
  have hLog := (Real.contDiffAt_log.mpr (div_pos hB₀ hA₀).ne').comp x hRatio
  exact (hLog.div_const (2 * r j)).neg

/-- The strict derivative used by the original FN local inverse is the
actual Fréchet derivative of the finite route-word readout. -/
theorem actual_origin_intrinsic_shape_fn_hasStrictFDerivAt {g n k : ℕ}
    (W : ActualOriginShapeFNCode g n k) (r : Fin (pantsDimension g n) → ℝ) (hr : ∀ j, 0 < r j)
    (x : Fin k → ℝ) (hx : x ∈ actualOriginIntrinsicShapeFNDomain W r) :
    HasStrictFDerivAt (actualOriginIntrinsicShapeFN W r)
      (fderiv ℝ (actualOriginIntrinsicShapeFN W r) x) x :=
  (actual_origin_intrinsic_shape_fn_contDiffAt W r hr x hx).hasStrictFDerivAt (by norm_num)

end WP.V5.Brownian.BC
