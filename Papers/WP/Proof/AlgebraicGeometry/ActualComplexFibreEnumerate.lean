import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetHorizontal

/-! Countable assembly of the oriented branch weights. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

namespace FibrePatch
open Forget


namespace Patch

variable {e : ℕ}

def empty (e : ℕ) : Patch e where
  dom := ∅
  fn := id
  deriv _ := 0
  share _ := 0
  measurable_dom := MeasurableSet.empty
  measurable_fn := measurable_id
  measurable_det := measurable_const
  measurable_share := measurable_const
  differentiable _ h := False.elim h
  injective := Function.injective_id.injOn
  supported := by simp

def restrict (p : Patch e) (s : Set (RealModel e)) (hs : MeasurableSet s) : Patch e :=
  { p with
    share := s.indicator p.share
    measurable_share := p.measurable_share.indicator hs
    supported := fun x hx => p.supported (fun h => hx (by simp [Set.indicator,h])) }

theorem enumerate {ι : Type} [Countable ι] (a : ι → Patch e) :
    ∃ b : ℕ → Patch e, (∀ n, b n = empty e ∨ ∃ i, b n = a i) ∧
      ∀ x, (∑' n, ((b n).share x : ℝ≥0∞)) = ∑' i, ((a i).share x : ℝ≥0∞) := by
  classical
  let _ := Encodable.ofCountable ι
  let f : ι → ℕ := Encodable.encode
  have hf : Function.Injective f := Encodable.encode_injective
  let b := Function.extend f a (fun _ => empty e)
  have hb (i : ι) : b (f i) = a i := hf.extend_apply _ _ i
  have he (n : ℕ) (h : ¬ ∃ i, f i = n) : b n = empty e :=
    Function.extend_apply' _ _ n h
  refine ⟨b,?_,?_⟩
  · intro n
    by_cases h : ∃ i, f i = n
    · obtain ⟨i,rfl⟩ := h
      exact Or.inr ⟨i,hb i⟩
    exact Or.inl (he n h)
  intro x
  refine tsum_eq_tsum_of_ne_zero_bij (fun i => f i.val)
    (fun i j h => Subtype.ext (hf h)) ?_ (fun i => by rw [hb])
  intro n hn
  change ((b n).share x : ℝ≥0∞) ≠ 0 at hn
  by_cases h : ∃ i, f i = n
  · obtain ⟨i,rfl⟩ := h
    exact ⟨⟨i,fun h => hn (by rw [hb];exact h)⟩,rfl⟩
  exact False.elim (hn (by simp [he n h,empty]))

end Patch

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
