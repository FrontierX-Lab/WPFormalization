import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeExitBudget

/-! The selected side of the gate lands on the original global descending ray. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

open Visibility

variable {V : Type} {n N i j k h m l B P : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour V} {low mid high u : ℤ} {x y w : Option V}
variable {s t : ℕ → ℕ} {right : Bool} {a b E A T r L : ℕ} {z top : ℤ}
variable {q : Forest} {d D : ℤ} {S R : ℕ}

theorem NearSide.aligned (h : NearSide c.contour a b A T right z r)
    (ho : Outside c.contour n a b right high)
    (ha : a ≤ A) (hT : A ≤ T) (hb : T ≤ b) (hn : b ≤ n)
    (hu : u < z - 2 * r) (hv : u < high)
    (hl : Landing c.contour A u l) (hr : Landing c.contour T u R) :
    ∃ j, Landing c.contour 0 u j ∧
      clockVertex c.contour (if right then R else l) = clockVertex c.contour j := by
  unfold Outside at ho
  cases right
  · change ∀ i ≤ a, high ≤ c.contour.label (c.contour.corner i) at ho
    refine ⟨l, ⟨Nat.zero_le _, hl.2.1, ?_⟩, rfl⟩
    intro i _ hi
    rcases le_or_gt A i with h₁ | h₁
    · exact hl.2.2 i h₁ hi
    rcases le_or_gt i a with he | he
    · exact hv.trans_le (ho i he)
    exact hu.trans_le (h i he.le (by omega) h₁.le)
  change ∀ i, b ≤ i → i ≤ n → high ≤ c.contour.label (c.contour.corner i) at ho
  have hx (i : ℕ) (h₁ : T ≤ i) (h₂ : i ≤ n) : u < c.contour.label (c.contour.corner i) := by
    rcases le_or_gt b i with he | he
    · exact hv.trans_le (ho i he h₂)
    exact hu.trans_le (h i (by omega) he.le h₁)
  have h₁ : c.contour.minimum ≤ u := (c.contour.minimum_le _).trans_eq hr.2.1
  have h₂ : u ≤ c.contour.label (c.contour.corner 0) := by
    have he := hx n (hb.trans hn) le_rfl
    have hz := corner_period c 0
    rw [Nat.zero_add] at hz
    rw [hz] at he
    exact he.le
  obtain ⟨i, hi⟩ := landing_exists h₁ h₂
  refine ⟨i, hi, ?_⟩
  change clockVertex c.contour R = _
  rw [hr.unique (hi.suffix (hb.trans hn) hx), clockVertex, corner_period c]
  rfl

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
