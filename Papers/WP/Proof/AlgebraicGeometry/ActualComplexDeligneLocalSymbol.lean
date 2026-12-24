import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneCommonAuxiliary
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneEnergyCurvature

/-! Local symbols on the original atlas. Neither the cardinalities of the moving
divisors nor their labelled supports need global choices. -/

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

structure Window (k : DetFrames P) (i : Index Y) where
  domain : Set (Model d)
  isOpen : IsOpen domain
  inside : domain ⊆ (P i).coordinates.domain
  u : ℕ
  v : ℕ
  data : ∀ x, x ∈ domain → Frames k i x u v
  coeff : Model d → ℂ
  value : ∀ x hx, coeff x = ((data x hx).adjust : ℂ)
  analytic : AnalyticOnNhd ℂ coeff domain

structure Windows (k : DetFrames P) where
  patch : ∀ i x, x ∈ (P i).coordinates.domain → Window k i
  contains : ∀ i x hx, x ∈ (patch i x hx).domain

theorem Window.nonzero (W : Window k i) (hx : x ∈ W.domain) :
    W.coeff x ≠ 0 := (W.value x hx).symm ▸ (W.data x hx).adjust.ne_zero

variable {s t : ℕ} {p : Frames k i x u v} {b : Frames k j y s t}
    {a : P.curve i x ⟶ P.curve j y} {c e : ℝ}

/-- Only equal-length symbols have to be compared. The matching of the two
lengths follows from the isomorphism of the underlying marked curves. -/
def Related (p : Frames k i x u v) (b : Frames k j y s t)
    (a : P.curve i x ⟶ P.curve j y) (c e : ℝ) : Prop :=
  ∀ b' : Frames k j y u v, HEq b' b → Overlap p b' (asFamilyIso a) c e

private theorem normalized {p q r : ℂˣ} {a : ℂ} {x y : ℝ}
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

theorem Related.adjusted (h : Related p b a c e) :
    Real.exp c / Complex.normSq (p.adjust : ℂ) =
      Complex.normSq (detScalar a k) * (Real.exp e / Complex.normSq (b.adjust : ℂ)) := by
  obtain ⟨rfl,rfl⟩ := Split.counts p b (asFamilyIso a)
  obtain ⟨w,hw⟩ := (h b HEq.rfl).change
  exact normalized (scalar a w) hw

theorem Related.same {s t : ℕ} {b : Frames k i x s t}
    (h : Related p b (𝟙 (P.curve i x)) c e) :
    Real.exp c / Complex.normSq (p.adjust : ℂ) =
      Real.exp e / Complex.normSq (b.adjust : ℂ) := by
  have h₁ := detScalar_comp (𝟙 (P.curve i x)) k (𝟙 (P.curve i x))
  rw [Category.id_comp] at h₁
  have h₂ : detScalar (𝟙 (P.curve i x)) k ≠ 0 := Units.ne_zero _
  have h₃ : detScalar (𝟙 (P.curve i x)) k = 1 :=
    mul_left_cancel₀ h₂ (h₁.symm.trans (mul_one _).symm)
  rw [h.adjusted, h₃, map_one, one_mul]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
