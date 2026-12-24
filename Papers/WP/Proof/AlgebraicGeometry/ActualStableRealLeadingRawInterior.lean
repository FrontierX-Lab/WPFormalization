import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingRawCuff

/-! Scaling of the nonseparating and separating terms, including unstable factors. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real

def rawLoop (g : ℕ) (x : ℝ) (L : List ℝ) :=
  rawInterior x (fun t s => mass (g - 1) (t :: s :: L))

def rawParts (g k : ℕ) (p : ℕ → Bool) (x : ℝ) (L : List ℝ) :=
  rawInterior x (fun t s =>
    mass k (t :: choose p L) * mass (g - k) (s :: choose (fun i => !p i) L))

theorem rawLoop_dilate (g : ℕ) (hg : 2 ≤ g) (x r : ℝ) (hr : 2 ≤ r) (L : List ℝ) :
    rawLoop g (r * x) (dilate r L) = r ^ degree g (L.length + 1) * loop g r x L := by
  have hd : degree g (L.length + 1) = 3 + degree (g - 1) (L.length + 2) := by
    unfold degree WP.dimension
    omega
  rw [rawLoop, hd, pow_add, loop]
  exact interior_dilate r (by linarith) _ _ _ _ fun t s =>
    mass_dilate (g - 1) (t :: s :: L) r hr

theorem product_dilate (g k : ℕ) (_hg : 2 ≤ g) (hk : k ≤ g) (r : ℝ) (hr : 2 ≤ r)
    (L M : List ℝ) (t s : ℝ) :
    mass k (r * t :: dilate r L) * mass (g - k) (r * s :: dilate r M) =
    r ^ (degree g (L.length + M.length + 1) - 3) *
      (sheet k r (t :: L) * sheet (g - k) r (s :: M)) := by
  change mass k (dilate r (t :: L)) * mass (g - k) (dilate r (s :: M)) = _
  rw [mass_dilate _ _ _ hr, mass_dilate _ _ _ hr, mul_mul_mul_comm, ← pow_add]
  by_cases hl : 2 < 2 * k + (L.length + 1)
  · by_cases hm : 2 < 2 * (g - k) + (M.length + 1)
    · simp only [List.length_cons]
      have h₁ := degree_stable _ _ hl
      have h₂ := degree_stable _ _ hm
      have h₃ := degree_stable g (L.length + M.length + 1) (by omega)
      rw [show degree k (L.length + 1) + degree (g - k) (M.length + 1) =
        degree g (L.length + M.length + 1) - 3 by omega]
    · simp [sheet, hm]
  · simp [sheet, hl]

theorem rawParts_dilate (g k : ℕ) (hg : 2 ≤ g) (hk : k ≤ g) (p : ℕ → Bool)
    (x r : ℝ) (hr : 2 ≤ r) (L : List ℝ) :
    rawParts g k p (r * x) (dilate r L) =
      r ^ degree g (L.length + 1) * parts g k p r x L := by
  rw [rawParts, dilate_choose, dilate_choose, parts]
  have hd : 3 ≤ degree g (L.length + 1) := by unfold degree WP.dimension; omega
  conv_rhs => rw [← Nat.add_sub_of_le hd, pow_add]
  refine interior_dilate r (by linarith) _ _ _ _ fun t s => ?_
  rw [product_dilate _ _ hg hk r hr, choose_card]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
