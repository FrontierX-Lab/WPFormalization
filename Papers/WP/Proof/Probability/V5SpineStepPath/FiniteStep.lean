import Papers.WP.Proof.Probability.V5SpineStepPath.Heaviside
import Papers.WP.Proof.Probability.V5SpineClassicalProposal.WhittTarget

/-! A literal finite sum of steps equals the ORIGINAL floor partial-sum path. -/
noncomputable section
open Set Filter
open scoped Topology
namespace WP.Probability.SpineStepPath
open SpineClassicalProposal

def stepValue (n : ℕ) (a : ℕ → ℝ) (t : Time) : ℝ :=
  (∑ i ∈ Finset.range (n+1), heaviside (((i+1 : ℕ) : ℝ)/((n+1 : ℕ) : ℝ)) (a i) t)/
    Real.sqrt ((n+1 : ℕ) : ℝ)

lemma stepValue_cadlag (n : ℕ) (a : ℕ → ℝ) : IsCadlag (stepValue n a) := by
  have hs : IsCadlag (fun t : Time => ∑ i ∈ Finset.range (n+1),
      heaviside (((i+1 : ℕ) : ℝ)/((n+1 : ℕ) : ℝ)) (a i) t) := by
    have h := Finset.sum_induction
      (fun i => heaviside (((i+1 : ℕ) : ℝ)/((n+1 : ℕ) : ℝ)) (a i))
      (fun f : Time → ℝ => IsCadlag f)
      (fun _ _ hf hg => hf.add hg) (IsCadlag.const (c:=(0 : ℝ)))
      (fun i _ => heaviside_cadlag _ _) (s:=Finset.range (n+1))
    convert h using 1
    funext t
    simp only [Finset.sum_apply]
  exact hs.continuous_comp (continuous_id.div_const _)

lemma stepValue_eq_scaledSum {Ω : Type} (D : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (t : Time) :
    stepValue n (fun i => D i ω) t=scaledSum D n t.val ω := by
  let N : ℕ := n+1
  let m : ℕ := ⌊(N : ℝ)*t.val⌋₊
  have hN : (0 : ℝ)  <  N := by dsimp [N];positivity
  have ht0 : (0 : ℝ)  ≤  (N : ℝ)*t.val := mul_nonneg (le_of_lt hN) t.property.1
  have hm : m  ≤  N := by
    have h := Nat.floor_mono (mul_le_of_le_one_right (le_of_lt hN) t.property.2)
    simpa only [m,Nat.floor_natCast] using h
  have he (i : ℕ) : (((i+1 : ℕ) : ℝ)/(N : ℝ)  ≤  t.val) ↔ i < m := by
    rw [div_le_iff₀ hN]
    constructor
    · intro hi
      have hi' : i+1  ≤  m := (Nat.le_floor_iff ht0).mpr (by simpa only [mul_comm] using hi)
      omega
    · intro hi
      have hi' : i+1  ≤  m := by omega
      have h := (Nat.le_floor_iff ht0).mp hi'
      simpa only [mul_comm] using h
  change (∑ i ∈ Finset.range N, heaviside (((i+1 : ℕ) : ℝ)/(N : ℝ)) (D i ω) t)/
    Real.sqrt (N : ℝ)=(∑ i ∈ Finset.range m, D i ω)/Real.sqrt (N : ℝ)
  simp_rw [heaviside,he]
  congr 1
  calc
    _ = ∑ i ∈ Finset.range m, if i < m then D i ω else 0 := by
      symm
      apply Finset.sum_subset (Finset.range_mono hm)
      intro i _ hi
      exact ite_eq_right (by simpa only [Finset.mem_range] using hi)
    _ = _ := Finset.sum_congr rfl (fun i hi => ite_eq_left (Finset.mem_range.mp hi))

def stepPath {Ω : Type} (D : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Path :=
  ⟨stepValue n (fun i => D i ω),stepValue_cadlag n (fun i => D i ω)⟩

lemma stepPath_val {Ω : Type} (D : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (t : Time) :
    (stepPath D n ω).val t=scaledSum D n t.val ω := stepValue_eq_scaledSum D n ω t

end WP.Probability.SpineStepPath
