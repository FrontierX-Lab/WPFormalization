import Papers.WP.Proof.AlgebraicGeometry.ActualComplexIntegralCompactness
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Order.Filter.Germ.Basic

/-! Valuation of complex families modulo an ultrafilter by boundedness. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Ultra

variable {I : Type} (l : Ultrafilter I)

abbrev FieldOf := Germ (l : Filter I) ℂ

def Near (x : FieldOf l) (z : ℂ) : Prop :=
  ∃ u : I → ℂ, (u : FieldOf l) = x ∧ Tendsto u (l : Filter I) (𝓝 z)

variable {l} {x y : FieldOf l} {z w : ℂ}

theorem near_coe {u : I → ℂ} : Near l u z ↔ Tendsto u (l : Filter I) (𝓝 z) := by
  constructor
  · rintro ⟨v,hv,h⟩
    exact h.congr' (Germ.coe_eq.mp hv)
  · exact fun h => ⟨u, rfl, h⟩

theorem Near.unique (h : Near l x z) (e : Near l x w) : z = w := by
  obtain ⟨v, rfl, hv⟩ := h
  exact tendsto_nhds_unique hv (near_coe.mp e)

theorem Near.add (h : Near l x z) (e : Near l y w) : Near l (x + y) (z + w) := by
  obtain ⟨a,rfl,ha⟩ := h
  obtain ⟨b,rfl,hb⟩ := e
  exact ⟨a + b, Germ.coe_add _ _, ha.add hb⟩

theorem Near.mul (h : Near l x z) (e : Near l y w) : Near l (x * y) (z * w) := by
  obtain ⟨a,rfl,ha⟩ := h
  obtain ⟨b,rfl,hb⟩ := e
  exact ⟨a * b, Germ.coe_mul _ _, ha.mul hb⟩

theorem Near.neg (h : Near l x z) : Near l (-x) (-z) := by
  obtain ⟨a,rfl,ha⟩ := h
  exact ⟨-a, Germ.coe_neg _, ha.neg⟩

variable (l)

def finite : ValuationSubring (FieldOf l) where
  carrier := {x | ∃ z, Near l x z}
  zero_mem' := ⟨0, 0, Germ.coe_zero, tendsto_const_nhds⟩
  one_mem' := ⟨1, 1, Germ.coe_one, tendsto_const_nhds⟩
  add_mem' := by rintro _ _ ⟨_,ha⟩ ⟨_,hb⟩; exact ⟨_, ha.add hb⟩
  mul_mem' := by rintro _ _ ⟨_,ha⟩ ⟨_,hb⟩; exact ⟨_, ha.mul hb⟩
  neg_mem' := by rintro _ ⟨_,ha⟩; exact ⟨_, ha.neg⟩
  mem_or_inv_mem' x := by
    induction x using Germ.inductionOn with
    | _ f =>
      have go (g : I → ℂ) (hg : ∀ᶠ i in (l : Filter I), ‖g i‖ ≤ 1) :
          ∃ z, Near l g z := by
        obtain ⟨z, _, hz⟩ := ultralimit_of_mem (l := l) (isCompact_closedBall (0 : ℂ) 1)
          (f := g) (by simpa [Metric.mem_closedBall] using hg)
        exact ⟨z, near_coe.mpr hz⟩
      have h : ∀ᶠ i in (l : Filter I), ‖f i‖ ≤ 1 ∨ ‖(f⁻¹) i‖ ≤ 1 := by
        filter_upwards with i
        rcases le_total ‖f i‖ 1 with h | h
        · exact Or.inl h
        · right
          rw [Pi.inv_apply, norm_inv]
          exact inv_le_one_of_one_le₀ h
      exact (Ultrafilter.eventually_or.mp h).imp (go f) (go (f⁻¹))

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Ultra
