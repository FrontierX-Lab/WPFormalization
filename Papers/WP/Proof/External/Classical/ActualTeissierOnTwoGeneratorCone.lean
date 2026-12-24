import Papers.WP.Proof.External.Classical.ActualNefOnIntegralTwists
import Papers.WP.Proof.External.Classical.ActualExactSurfaceCutsDescend

/-!
# Two-generator nef cone from positive integral slice data

Simultaneous rounding with a common denominator suffices to pass from
positive integral classes to the entire nonnegative real quadrant.
There is no topology on the intersection algebra.
-/

noncomputable section
set_option autoImplicit false

open Filter
open scoped Topology

namespace WP.NefFoundations

/-- Coefficients strictly inside the integral quadrant. -/
def positiveIntegralPairs : Set (ℝ × ℝ) :=
  {z | ∃ i j : ℕ, z = ((i : ℝ) + 1, (j : ℝ) + 1)}

private def upperStep (a : ℝ) (n : ℕ) : ℝ :=
  ((⌊a * ((n : ℝ) + 1)⌋₊ : ℝ) + 1) / ((n : ℝ) + 1)

private theorem upperStep_tendsto {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (upperStep a) atTop (𝓝 a) := by
  have ht : Tendsto (fun n : ℕ => a + 1 / ((n : ℝ) + 1)) atTop (𝓝 a) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := a)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
  · intro n
    exact (le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
      (Nat.lt_floor_add_one (a * (n + 1))).le
  · intro n
    have hp : 0 < (n : ℝ) + 1 := by positivity
    apply (div_le_iff₀ hp).mpr
    rw [add_mul, div_mul_cancel₀ _ hp.ne']
    exact add_le_add_left (Nat.floor_le (mul_nonneg ha hp.le)) _

/-- The limit cone includes both edges and the origin. -/
theorem closure_positiveIntegralPairs :
    closure (positiveDivisorRays positiveIntegralPairs) =
      {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2} := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd))
    rintro _ ⟨s, _, hs, ⟨i, j, rfl⟩, rfl⟩
    change 0 ≤ s * ((i : ℝ) + 1) ∧ 0 ≤ s * ((j : ℝ) + 1)
    constructor <;> positivity
  · rintro ⟨a, b⟩ ⟨ha, hb⟩
    apply isClosed_closure.mem_of_tendsto
      ((upperStep_tendsto ha).prodMk_nhds (upperStep_tendsto hb))
    apply Eventually.of_forall
    intro n
    apply subset_closure
    refine ⟨1 / ((n : ℝ) + 1), _, by positivity,
      ⟨⌊a * ((n : ℝ) + 1)⌋₊, ⌊b * ((n : ℝ) + 1)⌋₊, rfl⟩, ?_⟩
    ext <;> simp only [upperStep, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      div_eq_mul_inv, one_mul, mul_comm]

variable {A : Type} [CommRing A] [Algebra ℝ A]

/-- The cone uses real coefficients, including the two generators. -/
def twoClassCone (x y : A) (z : A) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = a • x + b • y

/-- Only strictly positive integral combinations require geometric input. -/
def IntegralPencilCuts (K : Type) [Field K] (I : A →ₗ[ℝ] ℝ) (x y : A) (d : ℕ) : Prop :=
  ∀ i j u v k : ℕ, 1 ≤ k → k < d →
    let a := ((i : ℝ) + 1) • x + ((j : ℝ) + 1) • y
    let b := ((u : ℝ) + 1) • x + ((v : ℝ) + 1) • y
    ExactSurfaceCycleCut K (fun t => I (a ^ (d - t) * b ^ t)) k

theorem IntegralPencilCuts.teissier {K : Type} [Field K]
    {I : A →ₗ[ℝ] ℝ} {x y : A} {d : ℕ} (h : IntegralPencilCuts K I x y d)
    (a b : A) (ha : twoClassCone x y a) (hb : twoClassCone x y b)
    (k : ℕ) (hk : 1 ≤ k) (hd : k < d) :
    I (a ^ (d - (k - 1)) * b ^ (k - 1)) * I (a ^ (d - (k + 1)) * b ^ (k + 1)) ≤
      I (a ^ (d - k) * b ^ k) ^ 2 := by
  let D : ℝ × ℝ →ₗ[ℝ] A :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight x + (LinearMap.snd ℝ ℝ ℝ).smulRight y
  have mem (z : A) (hz : twoClassCone x y z) :
      z ∈ D '' closure (positiveDivisorRays positiveIntegralPairs) := by
    obtain ⟨s, t, hs, ht, rfl⟩ := hz
    rw [closure_positiveIntegralPairs]
    exact ⟨(s, t), ⟨hs, ht⟩, rfl⟩
  refine mixedDegree_on_closed_rays D I positiveIntegralPairs d k hk hd ?_ (mem a ha) (mem b hb)
  rintro _ ⟨i, j, rfl⟩ _ ⟨u, v, rfl⟩
  exact (h i j u v k hk hd).teissier

end WP.NefFoundations
