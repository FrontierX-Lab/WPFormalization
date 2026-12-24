import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSymbolChange

/-! Descent of a norm in moving symbols to the true holomorphic determinant line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {g n d u v : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} {R : P.Pairs} {k : DetFrames P}
    {i j : Index Y} {x y : Model d}

structure Charts (k : DetFrames P) (u v : ℕ) where
  data : ∀ i x, x ∈ (P i).coordinates.domain → Frames k i x u v
  coeff : Index Y → Model d → ℂ
  value : ∀ i x hx, coeff i x = ((data i x hx).adjust : ℂ)
  analytic : ∀ i, AnalyticOnNhd ℂ (coeff i) (P i).coordinates.domain

/-- Descent uses only evaluations on the finite auxiliary and moving divisors. -/
structure Weights (C : Charts k u v) where
  norm : Index Y → Model d → ℝ
  pos : ∀ i x, x ∈ (P i).coordinates.domain → 0 < norm i x
  smooth : ∀ i, ContDiffOn ℝ ∞ (norm i) (P i).coordinates.domain
  change : ∀ i j x y hx hy (a : P.curve i x ⟶ P.curve j y),
    ∃ h : Symbol.Comparison (C.data i x hx) (C.data j y hy) (asFamilyIso a),
      norm i x = Complex.normSq (h.ratio : ℂ) * norm j y

variable {C : Charts k u v} (W : Weights C)

theorem Charts.nonzero (C : Charts k u v) (hx : x ∈ (P i).coordinates.domain) :
    C.coeff i x ≠ 0 := (C.value i x hx).symm ▸ (C.data i x hx).adjust.ne_zero

private theorem descend {p q r : ℂˣ} {a : ℂ} {x y : ℝ}
    (ha : a = ((q / p * r : ℂˣ) : ℂ)) (h : x = Complex.normSq (r : ℂ) * y) :
    x / Complex.normSq (p : ℂ) =
      Complex.normSq a * (y / Complex.normSq (q : ℂ)) := by
  have hp := (Complex.normSq_pos.mpr p.ne_zero).ne'
  have hq := (Complex.normSq_pos.mpr q.ne_zero).ne'
  have e : a * (p : ℂ) = (q : ℂ) * (r : ℂ) := by
    rw [ha]
    exact congrArg Units.val (show q / p * r * p = q * r by
      rw [mul_right_comm, div_mul_cancel])
  have he := congrArg Complex.normSq e
  rw [map_mul, map_mul] at he
  rw [h, ← mul_div_assoc, div_eq_div_iff hp hq]
  calc
    _ = Complex.normSq (q : ℂ) * Complex.normSq (r : ℂ) * y := by ring
    _ = _ := by rw [← he]; ring

theorem Weights.overlap (b : Arrow R) (hx : x ∈ (diagram R).overlap b) :
    W.norm b.i x / Complex.normSq (C.coeff b.i x) =
      Complex.normSq ((detLine R k).changeFrame b x) *
      (W.norm b.j ((diagram R).arrow b x) /
        Complex.normSq (C.coeff b.j ((diagram R).arrow b x))) := by
  have h₁ := b.branch.source hx
  have h₂ := b.branch.target (b.branch.change.map_source hx)
  obtain ⟨e, he⟩ := exists_iso_of_point h₁ h₂ (b.branch.left x hx) (b.branch.right x hx)
  obtain ⟨h, hv⟩ := W.change _ _ _ _ h₁ h₂ e
  rw [C.value _ _ h₁, C.value b.j ((diagram R).arrow b x) h₂]
  exact descend (point e h₁ h₂ he h) hv

def Weights.metric (R : P.Pairs) : Hermitian.Metric (detLine R k) where
  normSq i x := W.norm i x / Complex.normSq (C.coeff i x)
  positive i _ hx := div_pos (W.pos i _ hx) (Complex.normSq_pos.mpr (C.nonzero hx))
  smooth i x hx := by
    have h := ((C.analytic i x hx).restrictScalars (𝕜 := ℝ)).contDiffAt
      (n := ∞)
    have hs : ContDiffAt ℝ ∞ (fun y => Complex.normSq (C.coeff i y)) x := by
      simp only [Complex.normSq_eq_norm_sq]
      exact h.norm_sq ℂ
    exact (W.smooth i x hx).div hs.contDiffWithinAt (Complex.normSq_pos.mpr (C.nonzero hx)).ne'
  compatible b _ hx := W.overlap b hx

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
