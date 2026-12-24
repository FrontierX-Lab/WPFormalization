import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneEnergyChange

/-! Comparing local fibre energies on arbitrary overlap arrows. -/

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

open MeasureTheory Metric

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n k l u v : ℕ} {F G : StableMarkedCurveFamily ground g n}
    {x : Triple F} {y : Triple G} {p q : Data x k l} {D : Cut F 3 u} {E : Cut F 2 v}

variable {a : F ≅ G} {b : Data y k l}

/-- Present the two local potentials on a single fibre, with a common auxiliary
section. The Hilbert space of gradients may vary with the fibre. -/
inductive Overlap (p : Data x k l) (b : Data y k l) (a : F ≅ G) : ℝ → ℝ → Prop
  | common {X V H : Type} [AddCommGroup V] [Module ℝ V]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (I : Energy X V H) (h : Symbol.Comparison p b a) (s s' t : V)
      (L : I.Localization (p.move a y h.cubic h.quad) b h.D h.E s s' t) :
      Overlap p b a (I.potential h.src s t) (I.potential h.tgt s' t)

/-- The common auxiliary section need not coincide with either one originally used. -/
theorem Overlap.distinct
    {X V H : Type} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {I : Energy X V H} {s s' t t' t₀ : V} (h : Symbol.Comparison p b a)
    {r₁ r₂ r₃ : Data y h.u h.v}
    (hD : r₃.cubic = h.D) (hE : r₃.quad = h.E)
    (h₁ : (p.move a y h.cubic h.quad).Allowed r₁.cubic r₁.quad)
    (h₂ : b.Allowed r₂.cubic r₂.quad)
    (c₁ : Good r₁.cubic) (q₁ : Good r₁.quad)
    (c₂ : Good r₂.cubic) (q₂ : Good r₂.quad)
    (l₁ : I.Localization r₁ r₃ (p.move a y h.cubic h.quad).cubic
      (p.move a y h.cubic h.quad).quad t t₀ s)
    (l₂ : I.Localization r₂ r₃ b.cubic b.quad t' t₀ s')
    (l₃ : I.Localization (p.move a y h.cubic h.quad) b h.D h.E s s' t₀) :
    Overlap p b a (I.potential h₁ s t) (I.potential h₂ s' t') := by
  have c₃ : Good r₃.cubic := hD.symm ▸ h.goodD
  have q₃ : Good r₃.quad := hE.symm ▸ h.goodE
  have j₁ : (p.move a y h.cubic h.quad).Allowed r₃.cubic r₃.quad := by
    rw [hD, hE]
    exact h.src
  have j₂ : b.Allowed r₃.cubic r₃.quad := by
    rw [hD, hE]
    exact h.tgt
  rw [Energy.auxiliary l₁ h₁ j₁ c₁ q₁ c₃ q₃, Energy.auxiliary l₂ h₂ j₂ c₂ q₂ c₃ q₃]
  simp only [hD, hE]
  exact Overlap.common I h s s' t₀ l₃

theorem Overlap.change {c d : ℝ} (L : Overlap p b a c d) :
    ∃ h : Symbol.Comparison p b a,
      Real.exp c = Complex.normSq (h.ratio : ℂ) * Real.exp d := by
  cases L with
  | common I h s s' t l =>
    refine ⟨h, ?_⟩
    have he : I.potential h.src s t - I.potential h.tgt s' t = logSq h.ratio :=
      l.exchange h.src h.tgt
    rw [sub_eq_iff_eq_add.mp he, Real.exp_add, logSq,
      Real.exp_log (Complex.normSq_pos.mpr h.ratio.ne_zero)]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
