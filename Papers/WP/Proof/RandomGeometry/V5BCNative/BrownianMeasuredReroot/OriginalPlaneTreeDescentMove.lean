import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDescentOrient

/-! Read the marked distance profile as a label in the exchanged sample.
Each vertex can be represented by a contour slot with error at most one. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open SignedPlaneTree
variable (n : ℕ) (x y : Input n)

def stepDist : x.1.Point → x.1.Point → ℕ := (x.1.graph (Nat.succ_pos n)).dist

theorem stepDist_triangle (a b c : x.1.Point) :
    stepDist n x a c ≤ stepDist n x a b + stepDist n x b c :=
  (x.1.contour (Nat.succ_pos n)).repointed_successorGraph_connected.dist_triangle

theorem stepDist_comm (a b : x.1.Point) : stepDist n x a b = stepDist n x b a :=
  SimpleGraph.dist_comm

theorem graphD_eq (a b : x.1.Point) :
    graphD n x a b = scale (n + 1) * stepDist n x a b := rfl

theorem falls_iff (B : ℕ) (a b : x.1.Point) :
    falls n x B a b ↔ stepDist n x a b + stepDist n x b none ≤ stepDist n x a none + B := by
  let c := (originalPlaneLabelledTreeContour (Nat.succ_pos n) x.1.1).contour
  have h (v : x.1.Point) :
      (stepDist n x v none : ℤ) = c.pointedLabel v - c.minimum + 1 := by
    cases v with
    | none =>
      change (c.successorGraph.dist none none : ℤ) = _
      rw [SimpleGraph.dist_self, CyclicLabelledContour.pointedLabel]
      omega
    | some v => exact c.successorGraph_dist_point v
  change (stepDist n x a b : ℤ) + c.pointedLabel b - c.pointedLabel a ≤ _ ↔ _
  have ha := h a
  have hb := h b
  omega

def translates (f : y.1.Point → I) : Prop :=
  let D := stepDist n y
  let E := stepDist n x
  let v := readVertex n x ∘ f
  (∀ a b, E (v a) (v b) ≤ D a b + 2) ∧
  (∀ a, E (readVertex n x 0) (v a) ≤ D (readVertex n y 0) a + 2) ∧
  (∀ a, E (v a) x.2.1 ≤ D a none + 1) ∧
    ∀ (B : ℕ) (a b), drops D y.2.1 B a b → falls n x (B + 4) (v a) (v b)

theorem exists_translates (he : Exchanges (Nat.succ_pos n) x y) :
    ∃ f : y.1.Point → I, translates n x y f := by
  obtain ⟨g, ha, hb, _⟩ := he
  let h := Nat.succ_pos n
  let F := send h g
  let D := stepDist n y
  let E := stepDist n x
  have eq (a b : x.1.Point) : E a b = D (F a) (F b) := (send_dist h g a b).symm
  have hf (u : y.1.Point) : ∃ s : I, D (F (readVertex n x s)) u ≤ 1 := by
    obtain ⟨s, hs⟩ := represents_exists h x.1.1 (send h g.symm u)
    refine ⟨s, ?_⟩
    have hh : E (readVertex n x s) (send h g.symm u) ≤ 1 := represents_dist h x.1.1 _ _ hs
    rw [eq, show F (send h g.symm u) = u from send_right_inverse _ _ _] at hh
    exact hh
  choose f hf using hf
  let v := readVertex n x ∘ f
  have tr (a b c) : D a c ≤ D a b + D b c := stepDist_triangle n y a b c
  have h₀ (a b : y.1.Point) (w : x.1.Point) (hw : D (F w) a ≤ 1) :
      E w (v b) ≤ D a b + 2 := by
    rw [eq]
    have hi : D b (F (v b)) ≤ 1 := (stepDist_comm n y _ _).trans_le (hf b)
    exact (tr _ a _).trans ((Nat.add_le_add hw
      ((tr a b _).trans (Nat.add_le_add_left hi _))).trans (by omega))
  have h₁ (a b) : E (v a) (v b) ≤ D a b + 2 := h₀ a b _ (hf a)
  refine ⟨f, h₁, fun a => h₀ _ a _ (carries_root h g), ?_, ?_⟩
  · intro a
    change E (v a) x.2.1 ≤ D a none + 1
    rw [eq, show F x.2.1 = none from hb]
    exact (tr _ a _).trans ((Nat.add_le_add_right (hf a) _).trans (by omega))
  · intro B a b hd
    rw [falls_iff]
    change E (v a) (v b) + E (v b) none ≤ E (v a) none + (B + 4)
    have hu : E (v b) none ≤ D b y.2.1 + 1 := by
      rw [eq, show F none = y.2.1 from ha]
      exact (tr _ b _).trans ((Nat.add_le_add_right (hf b) _).trans (by omega))
    have hl : D a y.2.1 ≤ E (v a) none + 1 := by
      rw [eq, show F none = y.2.1 from ha]
      have hv : D a (F (v a)) ≤ 1 := (stepDist_comm n y _ _).trans_le (hf a)
      exact (tr _ (F (v a)) _).trans ((Nat.add_le_add_right hv _).trans (by omega))
    have ht := h₁ a b
    have hh : D a b + D b y.2.1 ≤ D a y.2.1 + B := hd.2
    omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
