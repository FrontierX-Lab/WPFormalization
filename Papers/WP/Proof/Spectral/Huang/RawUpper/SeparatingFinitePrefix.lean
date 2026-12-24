import Papers.WP.Proof.Spectral.Huang.RawUpper.RawFinitePrefix

/-! The full finite-genus prefix of the actual separating near/deep sums. -/
noncomputable section
namespace WP.V5.Spectral.RawUpper
open WP WP.External

structure BoundedSeparatingData (D : ℕ) where
  g : Fin D
  n : Fin D
  r : Fin D
  J : Fin D
  deriving Fintype

theorem separating_raw_upper_finite_prefix {P : PsiTheory}
    (G : WeilPeterssonGeometry P) (F : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ g n r J : ℕ, ∀ Θ : ℝ,
      3 ≤ g → g ≤ F → 1 ≤ r → RawTailDomain g n 1 (r-1) J → 1 ≤ Θ →
      separatingNearTail G g n r J ≤
        12*B*Θ*(r.factorial:ℝ)/(g:ℝ)^r*(n+1:ℝ)^(r+1) ∧
      separatingDeepTail G g n r J ≤
        B*Θ*(g+1:ℝ)*2^n/(Nat.choose (ambientFactorialIndex g n) J:ℝ) := by
  let near (d : BoundedSeparatingData (3*F+4)) : ℝ :=
    separatingNearTail G d.g d.n d.r d.J * (d.g:ℝ)^d.r.val /
      (12*(d.r.val.factorial:ℝ)*(d.n+1:ℝ)^(d.r.val+1))
  let deep (d : BoundedSeparatingData (3*F+4)) : ℝ :=
    separatingDeepTail G d.g d.n d.r d.J *
      (Nat.choose (ambientFactorialIndex d.g d.n) d.J:ℝ) /
        ((d.g+1:ℝ)*2^d.n.val)
  obtain ⟨B,hB,hbound⟩ := finite_family_upper (fun d => max (near d) (deep d))
  refine ⟨B,hB,?_⟩
  intro g n r J Θ hg hgF hr hd hΘ
  have hn : n ≤ g := by
    have hp : n+1 ≤ 128*((r-1)+1+1)*(n+1) := Nat.le_mul_of_pos_left _ (by omega)
    exact (Nat.le_succ n).trans (hp.trans hd.1)
  have ht : (r-1)+1+1 ≤ g := by
    have hp := Nat.le_mul_of_pos_right ((r-1)+1+1) (by omega : 0 < 128*(n+1))
    nlinarith [hd.1]
  have hJ := hd.2.2.2.2.2.2.1
  have hN := hd.2.2.1
  simp only [ambientFactorialIndex] at hJ hN
  have hgg : g < 3*F+4 := by omega
  have hnn : n < 3*F+4 := by omega
  have hrr : r < 3*F+4 := by omega
  have hJJ : J < 3*F+4 := by omega
  let d : BoundedSeparatingData (3*F+4) := ⟨⟨g,hgg⟩,⟨n,hnn⟩,⟨r,hrr⟩,⟨J,hJJ⟩⟩
  have hnear : near d ≤ B := (le_max_left _ _).trans (hbound d)
  have hdeep : deep d ≤ B := (le_max_right _ _).trans (hbound d)
  have hBT : B ≤ B*Θ := le_mul_of_one_le_right (by linarith) hΘ
  have hgp : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hchoose : 0 < (Nat.choose (ambientFactorialIndex g n) J:ℝ) := by
    exact_mod_cast Nat.choose_pos (show J ≤ ambientFactorialIndex g n by
      have := hd.2.2.2.2.2.2.1; omega)
  constructor
  · change separatingNearTail G g n r J*(g:ℝ)^r/
      (12*(r.factorial:ℝ)*(n+1:ℝ)^(r+1)) ≤ B at hnear
    have hh := (div_le_iff₀ (by positivity : 0 < 12*(r.factorial:ℝ)*(n+1:ℝ)^(r+1))).mp hnear
    have hm := mul_le_mul_of_nonneg_right hBT
      (by positivity : 0 ≤ 12*(r.factorial:ℝ)*(n+1:ℝ)^(r+1))
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos hgp r)).mpr
    exact hh.trans (by convert hm using 1; ring)
  · change separatingDeepTail G g n r J*
      (Nat.choose (ambientFactorialIndex g n) J:ℝ)/((g+1:ℝ)*2^n) ≤ B at hdeep
    have hh := (div_le_iff₀ (by positivity : 0 < (g+1:ℝ)*2^n)).mp hdeep
    have hm := mul_le_mul_of_nonneg_right hBT (by positivity : 0 ≤ (g+1:ℝ)*2^n)
    apply (le_div_iff₀ hchoose).mpr
    exact hh.trans (by convert hm using 1; ring)

end WP.V5.Spectral.RawUpper
