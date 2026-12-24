import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNormalizedAuxiliary

/-! A single common test surface proves the normalized overlap identity
from three localizations without any equations on log norms. -/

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

local notation "ground" => Spec (CommRingCat.of ℂ)

namespace Normalized

variable {g n k l u v d e : ℕ} {F G : StableMarkedCurveFamily ground g n}
    {x : Triple F} {y : Triple G} {p : Data x k l} {q : Data y k l}
    {D : Cut F 3 u} {E : Cut F 2 v}

variable {c w : ℂ} {a : F ≅ G} {P : Resolved x k l c} {Q : Resolved y k l w}
    {X V H : Type} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (I : Energy X V H)

theorem height_eq (h : p.Allowed D E) (h₀ : incoming h = 1) (s t : V) :
    I.potential h s t = I.height s t := by
  rw [Energy.potential,h₀,logSq,Units.val_one,map_one,Real.log_one,sub_zero]

namespace Comparison

variable (B : Comparison P Q a) (s s' t t' r : V)
local notation "M" => P.norm.data.move a y B.h.cubic B.h.quad

theorem overlap
    (f : I.Localization B.first B.common (M).cubic (M).quad t r s)
    (g : I.Localization B.second B.common Q.norm.data.cubic Q.norm.data.quad t' r s')
    (e : I.Localization M Q.norm.data B.h.D B.h.E s s' r) :
    Overlap P.norm.data Q.norm.data a (I.height s t) (I.height s' t') := by
  rw [← height_eq I B.allowed₁ B.one₁, ← height_eq I B.allowed₂ B.one₂]
  exact Overlap.distinct (r₁ := B.first) (r₂ := B.second) (r₃ := B.common)
    B.h B.commonD B.commonE B.allowed₁ B.allowed₂ B.good₁.1 B.good₁.2 B.good₂.1 B.good₂.2 f g e

theorem transition
    (f : I.Localization B.first B.common (M).cubic (M).quad t r s)
    (g : I.Localization B.second B.common Q.norm.data.cubic Q.norm.data.quad t' r s')
    (e : I.Localization M Q.norm.data B.h.D B.h.E s s' r) :
    Real.exp (I.height s t) / Complex.normSq c =
      Complex.normSq (x.transition y a : ℂ) *
        (Real.exp (I.height s' t') / Complex.normSq w) := by
  obtain ⟨b,hb⟩ := (overlap I B s s' t t' r f g e).change
  rw [P.adjust,Q.adjust,b.value]
  have hp := (Complex.normSq_pos.mpr P.norm.data.adjust.ne_zero).ne'
  have hq := (Complex.normSq_pos.mpr Q.norm.data.adjust.ne_zero).ne'
  rw [hb, Units.val_mul, Units.val_div_eq_div_val, map_mul, Complex.normSq_div]
  field_simp

end Comparison

end Normalized

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
