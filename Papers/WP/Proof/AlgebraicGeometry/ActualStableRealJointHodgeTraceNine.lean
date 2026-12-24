import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeBranches

/-! The ninth trace form of the Hodge transitions and its ten-arrow cocycle identity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {u : V}

private theorem wedge_append (p l : List (Gauge u)) : wedge (p ++ l) = wedge p * wedge l := by
  induction p with
  | nil => simp [wedge]
  | cons g p ih => simp only [List.cons_append,wedge,ih,mul_assoc]

private theorem undo_append (p l : List (Gauge u)) : undo (p ++ l) = undo l * undo p := by
  induction p with
  | nil => simp [undo]
  | cons g p ih => simp only [List.cons_append,undo,ih,mul_assoc]

private def interior (p l : List (Gauge u)) : Forms V :=
  (wedge p * merge l * undo (p ++ l)).trace

private theorem start (l : List (Gauge u)) : middle l = interior [] l := by
  simp only [middle,interior,List.nil_append,wedge,one_mul]

private theorem finish (p : List (Gauge u)) (f : Gauge u) : interior p [f] = 0 := by
  simp only [interior, merge, mul_zero, zero_mul, Matrix.trace_zero]

private theorem face [CompleteSpace V] {a b c : Patch u}
    (f : Arrow a b) (g : Arrow b c) (p l : List (Gauge u)) :
    interior p (f.gauge :: g.gauge :: l) =
      cup (p ++ (f.comp g).gauge :: l) - interior (p ++ [f.gauge]) (g.gauge :: l) := by
  have he : undo (p ++ (f.comp g).gauge :: l) = undo (p ++ f.gauge :: g.gauge :: l) := by
    rw [undo_append,undo_append,undo,undo,undo,f.comp_back]
    simp only [mul_assoc]
  rw [interior,interior,cup,merge,wedge_append p,wedge,wedge_snoc,List.append_assoc,
    List.singleton_append,he,f.comp_diff_eq,mul_sub,sub_mul,Matrix.trace_sub,
    mul_assoc (wedge p) f.gauge.diff]

variable {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ : Patch u}
    (f₁ : Arrow x₀ x₁) (f₂ : Arrow x₁ x₂) (f₃ : Arrow x₂ x₃)
    (f₄ : Arrow x₃ x₄) (f₅ : Arrow x₄ x₅) (f₆ : Arrow x₅ x₆)
    (f₇ : Arrow x₆ x₇) (f₈ : Arrow x₇ x₈) (f₉ : Arrow x₈ x₉)

/-- Trace of the nine entrywise differentials, closed by the inverse frame change. -/
def traceNine : Forms V :=
  cup [f₁.gauge, f₂.gauge, f₃.gauge, f₄.gauge, f₅.gauge,
    f₆.gauge, f₇.gauge, f₈.gauge, f₉.gauge]

/-- Every internal face uses the actual composed isomorphism of the two adjacent families. -/
theorem traceNine_cocycle [CompleteSpace V] (f₁₀ : Arrow x₉ x₁₀) :
    traceNine f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ f₁₀ -
    traceNine (f₁.comp f₂) f₃ f₄ f₅ f₆ f₇ f₈ f₉ f₁₀ +
    traceNine f₁ (f₂.comp f₃) f₄ f₅ f₆ f₇ f₈ f₉ f₁₀ -
    traceNine f₁ f₂ (f₃.comp f₄) f₅ f₆ f₇ f₈ f₉ f₁₀ +
    traceNine f₁ f₂ f₃ (f₄.comp f₅) f₆ f₇ f₈ f₉ f₁₀ -
    traceNine f₁ f₂ f₃ f₄ (f₅.comp f₆) f₇ f₈ f₉ f₁₀ +
    traceNine f₁ f₂ f₃ f₄ f₅ (f₆.comp f₇) f₈ f₉ f₁₀ -
    traceNine f₁ f₂ f₃ f₄ f₅ f₆ (f₇.comp f₈) f₉ f₁₀ +
    traceNine f₁ f₂ f₃ f₄ f₅ f₆ f₇ (f₈.comp f₉) f₁₀ -
    traceNine f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ (f₉.comp f₁₀) +
    traceNine f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ = 0 := by
  have h := cocycle f₁.gauge [f₂.gauge, f₃.gauge, f₄.gauge, f₅.gauge,
    f₆.gauge, f₇.gauge, f₈.gauge, f₉.gauge] f₁₀.gauge
  simp only [List.cons_append,List.nil_append,List.length_cons,List.length_nil] at h
  rw [start,face f₁ f₂,face f₂ f₃,face f₃ f₄,face f₄ f₅,face f₅ f₆,
    face f₆ f₇,face f₇ f₈,face f₈ f₉,face f₉ f₁₀,finish] at h
  simp only [List.cons_append,List.nil_append, sub_zero] at h
  norm_num at h
  unfold traceNine
  convert h using 1
  abel

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
