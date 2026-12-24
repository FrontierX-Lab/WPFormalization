import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePull
import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-! Real differential weights followed by a holomorphic exterior form.
On decomposable forms this is the determinant of the stacked covectors. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

variable {V U : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup U] [NormedSpace ℂ U] {n : ℕ}

variable (w : Fin n → V →L[ℝ] ℝ) (a : Fin n → V →L[ℂ] ℂ)

def stack : Fin (n + n) → V →L[ℝ] ℂ :=
  Fin.append (fun i => Complex.ofRealCLM.comp (w i)) (fun i => (a i).restrictScalars ℝ)

private def rows (x : Fin (n + n) → V) :=
  Matrix.of fun i j => stack w a i (x j)

private theorem vector_update [DecidableEq (Fin (n + n))] (x : Fin (n + n) → V)
    (i : Fin (n + n)) (y : V) :
    rows w a (Function.update x i y) =
      (rows w a x).updateCol i (fun j => stack w a j y) := by
  ext j k
  by_cases h : k = i <;> simp [rows, h]

private theorem form_update [DecidableEq (Fin n)] (x : Fin (n + n) → V)
    (i : Fin n) (b : V →L[ℂ] ℂ) :
    rows w (Function.update a i b) x =
      (rows w a x).updateRow (Fin.natAdd n i) (fun k => b (x k)) := by
  ext j k
  refine Fin.addCases (fun t => ?_) (fun t => ?_) j
  · have h : Fin.castAdd n t ≠ Fin.natAdd n i := by
      intro e
      have t' : t.val = n + i.val := congrArg Fin.val e
      omega
    simp only [rows, Matrix.of_apply, stack, Matrix.updateRow_apply, ite_eq_right h,
      Fin.append_left]
  · simp only [rows, Matrix.of_apply, stack, Matrix.updateRow_apply, Fin.natAdd_inj,
      Fin.append_right]
    by_cases h : t = i
    · rw [h, Function.update_self, ite_eq_left rfl]
      rfl
    rw [Function.update_of_ne h, ite_eq_right h]

private abbrev standardEq (q : ℕ) : DecidableEq (Fin q) := inferInstance

private def basicForm : V [⋀^Fin (n + n)]→L[ℝ] ℂ where
  toFun x := (rows w a x).det
  map_update_add' x i u v := by
    rename_i d
    cases Subsingleton.elim (standardEq (n + n)) d
    rw [vector_update, vector_update, vector_update]
    have h : (fun j => stack w a j (u + v)) =
        (fun j => stack w a j u) + (fun j => stack w a j v) := by
      funext j
      exact map_add _ _ _
    rw [h]
    exact Matrix.det_updateCol_add (rows w a x) i (fun j => stack w a j u)
      (fun j => stack w a j v)
  map_update_smul' x i r v := by
    rename_i d
    cases Subsingleton.elim (standardEq (n + n)) d
    rw [vector_update, vector_update]
    have h : (fun j => stack w a j (r • v)) = (r : ℂ) • (fun j => stack w a j v) := by
      funext j
      rw [map_smul, Pi.smul_apply, Complex.real_smul]
      rfl
    rw [h, Complex.real_smul]
    exact Matrix.det_updateCol_smul (rows w a x) i (r : ℂ) (fun j => stack w a j v)
  map_eq_zero_of_eq' x i j h ne := by
    apply Matrix.det_zero_of_column_eq ne
    intro k
    simp only [rows, Matrix.of_apply, h]
  cont := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    exact (stack w a i).continuous.comp (continuous_apply j)

private def simpleForm : (V →L[ℂ] ℂ) [⋀^Fin n]→ₗ[ℂ] (V [⋀^Fin (n + n)]→L[ℝ] ℂ) where
  toFun := basicForm w
  map_update_add' u i b c := by
    apply ContinuousAlternatingMap.ext
    intro x
    change (rows w (Function.update u i (b + c)) x).det =
      (rows w (Function.update u i b) x).det + (rows w (Function.update u i c) x).det
    rw [form_update, form_update, form_update]
    exact Matrix.det_updateRow_add _ _ (fun k => b (x k)) (fun k => c (x k))
  map_update_smul' u i r b := by
    apply ContinuousAlternatingMap.ext
    intro x
    change (rows w (Function.update u i (r • b)) x).det =
      r * (rows w (Function.update u i b) x).det
    rw [form_update, form_update]
    exact Matrix.det_updateRow_smul _ _ r (fun k => b (x k))
  map_eq_zero_of_eq' u i j h ne := by
    apply ContinuousAlternatingMap.ext
    intro x
    change (rows w u x).det = 0
    apply Matrix.det_zero_of_row_eq (show Fin.natAdd n i ≠ Fin.natAdd n j from
      mt (Fin.natAdd_inj n).mp ne)
    funext k
    simp only [rows, Matrix.of_apply, stack, Fin.append_right, h]

def complexTop : (⋀[ℂ]^n (V →L[ℂ] ℂ)) →ₗ[ℂ] (V [⋀^Fin (n + n)]→L[ℝ] ℂ) :=
  exteriorPower.alternatingMapLinearEquiv (simpleForm w)

theorem complexTop_simple (x : Fin (n + n) → V) :
    complexTop w (exteriorPower.ιMulti ℂ n a) x =
      (Matrix.of fun i j => stack w a i (x j)).det := by
  rw [complexTop, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

variable (f : U →L[ℂ] V)

theorem stack_pull (i : Fin (n + n)) (x : U) :
    stack (fun k => (w k).comp (f.restrictScalars ℝ)) (pre f ∘ a) i x =
      stack w a i (f x) := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · simp only [stack, Fin.append_left]
    rfl
  · simp only [stack, Fin.append_right]
    rfl

theorem complexTop_pull (T : ⋀[ℂ]^n (V →L[ℂ] ℂ)) (x : Fin (n + n) → U) :
    complexTop (fun k => (w k).comp (f.restrictScalars ℝ))
      (exteriorPower.map n (pre f) T) x = complexTop w T (f ∘ x) := by
  have h : T ∈ Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ n)) := by
    rw [exteriorPower.ιMulti_span]
    exact Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a, rfl⟩ := h
    rw [exteriorPower.map_apply_ιMulti, complexTop_simple, complexTop_simple]
    simp only [stack_pull, Function.comp_apply]
  | zero =>
    rw [map_zero, map_zero, map_zero]
    rfl
  | add _ _ _ _ h₁ h₂ =>
    simp only [map_add, ContinuousAlternatingMap.add_apply, h₁, h₂]
  | smul _ _ _ h =>
    simp only [map_smul, ContinuousAlternatingMap.smul_apply, h]

private def project (c : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ c)

/-- Stack the weight differentials before the complex exterior factor and take
the real part after multiplication by the normalization constant. -/
def realTop (c : ℂ) (w : Fin n → V →L[ℝ] ℝ) :
    (⋀[ℂ]^n (V →L[ℂ] ℂ)) →ₗ[ℝ] (V [⋀^Fin (n + n)]→L[ℝ] ℝ) where
  toFun T := (project c).compContinuousAlternatingMap (complexTop w T)
  map_add' T S := by
    apply ContinuousAlternatingMap.ext
    intro x
    change project c (complexTop w (T + S) x) =
      project c (complexTop w T x) + project c (complexTop w S x)
    rw [map_add, ContinuousAlternatingMap.add_apply, map_add]
  map_smul' r T := by
    apply ContinuousAlternatingMap.ext
    intro x
    change project c (complexTop w (r • T) x) = r • project c (complexTop w T x)
    rw [LinearMap.map_smul_of_tower, ContinuousAlternatingMap.smul_apply, map_smul]

theorem realTop_apply (c : ℂ) (T : ⋀[ℂ]^n (V →L[ℂ] ℂ)) (x : Fin (n + n) → V) :
    realTop c w T x = (c * complexTop w T x).re := rfl

theorem realTop_simple (c : ℂ) (x : Fin (n + n) → V) :
    realTop c w (exteriorPower.ιMulti ℂ n a) x =
      (c * (Matrix.of fun i j => stack w a i (x j)).det).re := by
  rw [realTop_apply, complexTop_simple]

/-- Naturality for complex linear changes of chart, with real weight differentials. -/
theorem realTop_pull (f : U →L[ℂ] V) (c : ℂ) (w : Fin n → V →L[ℝ] ℝ)
    (T : ⋀[ℂ]^n (V →L[ℂ] ℂ)) :
    realTop c (fun k => (w k).comp (f.restrictScalars ℝ)) (exteriorPower.map n (pre f) T) =
      (realTop c w T).compContinuousLinearMap (f.restrictScalars ℝ) := by
  apply ContinuousAlternatingMap.ext
  intro x
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, realTop_apply,
    realTop_apply, complexTop_pull]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
