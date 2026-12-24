import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeChordGeometry
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRepointArms
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeCertifiedStep

/-! A return of an arm to the first descent ray supplies a chord in the
original quotient. Neither uniqueness nor discreteness of geodesics is required. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory WP.V5.Brownian.TangentCoding
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open LimitComparison

def Directed (p : Observation) : Prop :=
  ∀ s t x y : I, ∀ h : ℝ, p.1.2 (s, x) ≤ 0 → p.1.2 (t, y) ≤ 0 →
    p.1.1.2 x - p.1.1.2 y = h → circleLabelCost 1 (extend p.1.1.2) x y ≤ h →
    p.1.1.2 s - p.1.1.2 t = h ∧ dist (proj p.1 s) (proj p.1 t) ≤ h

def armMiss (q : Observation) (N m : ℕ) (a L : ℝ) : Prop :=
  ∃ y : ℝ → I, y 0 = ray q.1.1.2 (m * a) ∧
    (∀ r, 0 ≤ r → r ≤ q.1.2 (y 0, q.2) →
      q.1.2 (y r, q.2) = q.1.2 (y 0, q.2) - r) ∧
    (∀ r t, 0 ≤ r → r ≤ t → t ≤ q.1.2 (y 0, q.2) → q.1.2 (y r, y t) = t - r) ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ N → L + 1 ≤ |t - m| →
      let b := |t - m| * a
      b ≤ q.1.2 (y 0, q.2) → 0 < q.1.2 (ray q.1.1.2 (t * a), y b)

def canonicalMiss (A : ℝ) (k j i : ℕ) : Set Observation :=
  {q | A⁻¹ ≤ depth q.1.1.2 ∧ depth q.1.1.2 ≤ A ∧
    2 ^ (j - k) ≤ i ∧ i + 2 ^ (j - k) < 2 ^ j ∧
    ∃ a : ℝ, 0 < a ∧ ((2 ^ j + 1 : ℕ) : ℝ) * a = depth q.1.1.2 ∧
      armMiss q (2 ^ j + 1) (i + 1) a ((4 / 3) ^ j)}

def labelProfile (p : Observation) (x : ℝ → I) (a t : ℝ) : ℝ := p.1.1.2 (x (t * a))

def defect (p : Observation) (x : ℝ → I) (a t : ℝ) : ℝ :=
  dist (proj p.1 0) (proj p.1 (x (t * a))) - t * a

variable {p q : Observation} {G : I → I → Prop} {x : ℝ → I}
  {N m : ℕ} {a L : ℝ}

theorem contact_of_return (h : Correspondence p q G) (hp : MetricBounds p.1)
    (hq : MetricBounds q.1) (hx : RayLift p q G x) (hd : Directed p)
    (ha : 0 < a) (hno : ¬armMiss q N m a L) :
    Chord.Contact (labelProfile p x a) (defect p x a) a L N m := by
  obtain ⟨X, Y, hA⟩ := h.exists_arm hp hq (hx.1 (m * a))
  by_contra hf
  apply hno
  refine ⟨Y, hA.2.1, ?_, ?_, ?_⟩
  · rw [hA.2.1]
    exact hA.2.2.2.1
  · rw [hA.2.1]
    exact fun r t hu hv hw => (hA.2.2.2.2 r t hu hv hw).2.2
  intro t ht htN hL b hb
  rw [hA.2.1] at hb
  have hb₀ : 0 ≤ b := by unfold b; positivity
  obtain ⟨he, hc, _⟩ := hA.2.2.2.2 0 b le_rfl hb₀ hb
  rw [sub_zero] at he hc
  by_contra! hy
  rw [← h.2.2.2.1 _ _ _ _ (hx.1 (t * a)) (hA.2.2.1 b)] at hy
  obtain ⟨hz, hs⟩ := hd (x (m * a)) (x (t * a)) (X 0) (X b) b
    (by rw [hA.1, hp.2.1]) hy he hc
  apply hf
  unfold b at hz hs
  rcases le_total (m : ℝ) t with hmt | htm
  · rw [abs_of_nonneg (sub_nonneg.mpr hmt)] at hL hz hs
    refine Or.inl ⟨t, by linarith only [hL], htN, hz, ?_⟩
    have htri := dist_triangle (proj p.1 0) (proj p.1 (x (m * a))) (proj p.1 (x (t * a)))
    unfold defect
    linarith only [hs, htri]
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr htm)] at hL hz hs
  refine Or.inr ⟨t, ht, by linarith only [hL], hz, ?_⟩
  have htri := dist_triangle (proj p.1 0) (proj p.1 (x (t * a))) (proj p.1 (x (m * a)))
  rw [dist_comm] at hs
  unfold defect
  linarith only [hs, htri]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
