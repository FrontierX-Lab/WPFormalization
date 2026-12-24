import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneEnergy

/-! Independence of the auxiliary rational section and transport of fibre potentials. -/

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

namespace Energy

variable {X V H : Type} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {I : Energy X V H} {s s' t t' : V}
    {r r' : Data x u v}

private theorem swapped (h : p.Allowed r.cubic r.quad)
    (hc : Good r.cubic) (hq : Good r.quad) : r.Allowed p.cubic p.quad where
  cubic := hc
  quad := hq
  cc := ⟨h.cc.right, h.cc.left⟩
  cq := ⟨h.qc.right, h.qc.left⟩
  qc := ⟨h.cq.right, h.cq.left⟩
  qq := ⟨h.qq.right, h.qq.left⟩

private theorem swap_value (h : p.Allowed r.cubic r.quad)
    (hc : Good r.cubic) (hq : Good r.quad) :
    outgoing (swapped (r := r) h hc hq) = incoming h := by
  unfold outgoing incoming
  rw [div_div_div_comm]

/-- Changing the auxiliary divisor does not change the logarithmic norm of a symbol.
Only the disks at the original symbol are used in this step. -/
theorem auxiliary (L : I.Localization r r' p.cubic p.quad t t' s)
    (h : p.Allowed r.cubic r.quad) (j : p.Allowed r'.cubic r'.quad)
    (hc : Good r.cubic) (hq : Good r.quad)
    (hc' : Good r'.cubic) (hq' : Good r'.quad) :
    I.potential h s t = I.potential j s t' := by
  have he := L.evaluate (swapped (r := r) h hc hq) (swapped (r := r') j hc' hq')
  rw [swap_value (r := r) h hc hq, swap_value (r := r') j hc' hq', logSq_div,
    symmetry I t s, symmetry I t' s] at he
  unfold potential
  apply sub_eq_zero.mp
  rw [sub_sub_sub_comm, he, sub_self]

variable {a : F ≅ G} {b : Data y k l} (h : Symbol.Comparison p b a)

/-- A common pair of cuts in an overlap can be different from the two choices
used to define the local norms. -/
theorem transfer
    {r₁ r₂ r₃ : Data y h.u h.v}
    (hD : r₃.cubic = h.D) (hE : r₃.quad = h.E)
    (h₁ : (p.move a y h.cubic h.quad).Allowed r₁.cubic r₁.quad)
    (h₂ : b.Allowed r₂.cubic r₂.quad)
    (c₁ : Good r₁.cubic) (q₁ : Good r₁.quad)
    (c₂ : Good r₂.cubic) (q₂ : Good r₂.quad)
    {t₀ : V}
    (l₁ : I.Localization r₁ r₃ (p.move a y h.cubic h.quad).cubic
      (p.move a y h.cubic h.quad).quad t t₀ s)
    (l₂ : I.Localization r₂ r₃ b.cubic b.quad t' t₀ s')
    (l₃ : I.Localization (p.move a y h.cubic h.quad) b h.D h.E s s' t₀) :
    I.potential h₁ s t - I.potential h₂ s' t' = logSq h.ratio := by
  have c₃ : Good r₃.cubic := hD.symm ▸ h.goodD
  have q₃ : Good r₃.quad := hE.symm ▸ h.goodE
  have j₁ : (p.move a y h.cubic h.quad).Allowed r₃.cubic r₃.quad := by
    rw [hD, hE]
    exact h.src
  have j₂ : b.Allowed r₃.cubic r₃.quad := by
    rw [hD, hE]
    exact h.tgt
  rw [auxiliary l₁ h₁ j₁ c₁ q₁ c₃ q₃, auxiliary l₂ h₂ j₂ c₂ q₂ c₃ q₃]
  simp only [hD, hE]
  exact l₃.exchange h.src h.tgt

end Energy

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
