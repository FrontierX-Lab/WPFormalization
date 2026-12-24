import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDescentRound

/-! Transfer the sampled descent in the second encoding to a mesh in
the first encoding. The distinguished point in the second encoding is
the uniform vertex in the first. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open SignedPlaneTree

def route {V : Type} (D : V → V → ℕ) (a b : V) (γ : ℕ → V) : Prop :=
  γ 0 = a ∧ γ (D a b) = b ∧ ∀ i r : ℕ, i ≤ r → r ≤ D a b → D (γ i) (γ r) ≤ r - i

variable (n : ℕ) (x y : Input n)

def rootSteps : ℕ := stepDist n y (readVertex n y 0) none

def descentExceptions (γ : ℕ → y.1.Point) (k j B : ℕ) : Finset ℕ :=
  exceptions (stepDist n y) y.2.1 B (γ ∘ atDepth (rootSteps n y) j) (2 ^ (j - k)) (2 ^ j)

def descentMesh (A : ℝ) (k j B : ℕ) (T : ℝ) : Prop :=
  let d := graphD n y (readVertex n y 0) none
  (2 * A)⁻¹ ≤ d → d ≤ 2 * A → ∃ γ, route (stepDist n y) (readVertex n y 0) none γ ∧
    ((descentExceptions n y γ k j B).card : ℝ) + 1 ≤ T

theorem depth_exchange (he : Exchanges (Nat.succ_pos n) x y) :
    let a := stepDist n x (readVertex n x 0) x.2.1
    rootSteps n y ≤ a + 1 ∧ a ≤ rootSteps n y + 1 := by
  obtain ⟨g, _, hb, _⟩ := he
  let p := send (Nat.succ_pos n) g (readVertex n x 0)
  let D := stepDist n y
  let r := readVertex n y 0
  have he' : stepDist n x (readVertex n x 0) x.2.1 = D p none := by
    rw [← hb]
    exact (send_dist _ _ _ _).symm
  have hp : D p r ≤ 1 := carries_root _ g
  have hq : D r p ≤ 1 := (stepDist_comm _ _ _ _).trans_le hp
  have h₁ : D r none ≤ D r p + D p none := stepDist_triangle n y _ _ _
  have h₂ : D p none ≤ D p r + D r none := stepDist_triangle n y _ _ _
  dsimp only
  rw [he']
  change D r none ≤ D p none + 1 ∧ D p none ≤ D r none + 1
  omega

private theorem left_bound {a b d : ℕ} {c A : ℝ} {k : ℕ}
    (hc : 0 ≤ c) (ha : c * a ≤ A) (hb : b ≤ d + 2)
    (hd : (d : ℝ) ≤ 2 * a / 2 ^ k + 2) : c * b ≤ 2 * A / 2 ^ k + 4 * c := by
  have he : (b : ℝ) ≤ 2 * a / 2 ^ k + 4 := by
    linarith only [hd, (show (b : ℝ) ≤ d + 2 by exact_mod_cast hb)]
  have ht := mul_le_mul_of_nonneg_left he hc
  rw [mul_add, ← mul_div_assoc, mul_left_comm c] at ht
  linarith only [ht, div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num :
    (0 : ℝ) ≤ 2)) (show (0 : ℝ) ≤ 2 ^ k by positivity)]

private theorem right_bound {a b d : ℕ} {c A : ℝ} {k : ℕ}
    (hc : 0 ≤ c) (ha : c * a ≤ A) (hb : b ≤ d + 1)
    (hd : (d : ℝ) ≤ 2 * a / 2 ^ k + 3) : c * b ≤ 2 * A / 2 ^ k + 4 * c := by
  have he : (b : ℝ) ≤ 2 * a / 2 ^ k + 4 := by
    linarith only [hd, (show (b : ℝ) ≤ d + 1 by exact_mod_cast hb)]
  have ht := mul_le_mul_of_nonneg_left he hc
  rw [mul_add, ← mul_div_assoc, mul_left_comm c] at ht
  linarith only [ht, div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num :
    (0 : ℝ) ≤ 2)) (show (0 : ℝ) ≤ 2 ^ k by positivity)]

private theorem edge_bound {a b d : ℕ} {c : ℝ} {j : ℕ} (hc : 0 ≤ c)
    (hb : b ≤ d + 2) (hd : (d : ℝ) ≤ a / 2 ^ j + 2) :
    c * b ≤ c * a / 2 ^ j + 4 * c := by
  have he : (b : ℝ) ≤ a / 2 ^ j + 4 := by
    linarith only [hd, (show (b : ℝ) ≤ d + 2 by exact_mod_cast hb)]
  have ht := mul_le_mul_of_nonneg_left he hc
  rw [mul_add, ← mul_div_assoc, mul_comm c 4] at ht
  exact ht

variable {n x y}

theorem verticalMesh_of_route {k j B : ℕ} {A T : ℝ} (hk : 1 ≤ k) (hj : k ≤ j)
    (he : Exchanges (Nat.succ_pos n) x y) (h₁ : spanLength n x ≤ A)
    {γ : ℕ → y.1.Point} (hr : route (stepDist n y) (readVertex n y 0) none γ)
    (hb : ((descentExceptions n y γ k j B).card : ℝ) + 1 ≤ T) :
    verticalMesh n x A k j (B + 4) T := by
  let d := rootSteps n y
  let a := stepDist n x (readVertex n x 0) x.2.1
  let l : ℕ := 2 ^ (j - k)
  let M : ℕ := 2 ^ j
  let u := γ ∘ atDepth d j
  let t := atDepth d j ∘ clamp l M
  have ht (i) : t i ≤ d := atDepth_le d j (clamp l M i)
    ((min_le_right _ _).trans ((Nat.sub_le _ _).trans (Nat.le_succ _)))
  obtain ⟨f, hstep, hleft, hright, hdrop⟩ := exists_translates _ _ _ he
  obtain ⟨bad, hbad, hgood⟩ := clamped_cover (stepDist n y) y.2.1 B u l M
  obtain ⟨hl, hu, hste⟩ := clamp_bounds (depth_exchange _ _ _ he).1 hk hj
  have hc := (scale_pos (n + 1)).le
  intro _ _
  refine ⟨fun i => f (γ (t i)), bad, le_trans ?_ hb, ?_, ?_, ?_⟩
  · exact_mod_cast hbad
  · have hh := hr.2.2 0 (t 0) (Nat.zero_le _) (ht _)
    rw [hr.1, Nat.sub_zero] at hh
    exact left_bound hc (show scale (n + 1) * a ≤ A from h₁)
      ((hleft _).trans (Nat.add_le_add_right hh _)) hl
  · have hh := hr.2.2 (t M) d (ht _) le_rfl
    rw [show γ d = none from hr.2.1] at hh
    exact right_bound hc (show scale (n + 1) * a ≤ A from h₁)
      ((hright _).trans (Nat.add_le_add_right hh _)) hu
  intro i _
  constructor
  · have hmon : t i ≤ t (i + 1) := atDepth_mono d j
      (show clamp l M i ≤ clamp l M (i + 1) by unfold clamp; omega)
    have hh := hr.2.2 (t i) (t (i + 1)) hmon (ht _)
    exact edge_bound hc ((hstep _ _).trans (Nat.add_le_add_right hh _)) (hste i)
  intro hi
  dsimp only
  by_cases he' : clamp l M i = clamp l M (i + 1)
  · left
    rw [falls_iff]
    have hte : t i = t (i + 1) := congrArg (atDepth d j) he'
    rw [hte, stepDist, SimpleGraph.dist_self, zero_add]
    exact Nat.le_add_right _ _
  have hli : clamp l M i = i := by unfold clamp at he' ⊢; omega
  have hri : clamp l M (i + 1) = i + 1 := by unfold clamp at he' ⊢; omega
  have hgi := (hgood i hi).resolve_left he'
  have ht₀ : γ (t i) = u i := congrArg u hli
  have ht₁ : γ (t (i + 1)) = u (i + 1) := congrArg u hri
  rw [ht₀, ht₁]
  exact hgi.imp (hdrop _ _ _) (hdrop _ _ _)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
