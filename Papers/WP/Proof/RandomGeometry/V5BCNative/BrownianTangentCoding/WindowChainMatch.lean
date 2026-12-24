import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.WindowLabelMatch

/-! A common localized chain carries both comparisons in Curien–Le Gall's
Lemma 6. The two finite representatives of plane time zero are identified
by the same lifetime tree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Metric
open scoped ENNReal NNReal

namespace WP.V5.Brownian.TangentCoding

/-- A map preserving tree identifications and bounding each label leg
bounds the entire target chain distance. -/
theorem chainEDistance_le_of_mapping {A B : Type*} {R : A → A → Prop} {S : B → B → Prop}
    {c : A → A → ℝ≥0∞} {d : B → B → ℝ≥0∞} (f : A → B)
    (hR : ∀ x y, R x y → S (f x) (f y)) (hc : ∀ x y, d (f x) (f y) ≤ c x y)
    (x y : A) : chainEDistance S d (f x) (f y) ≤ chainEDistance R c x y := by
  let _ : PseudoEMetricSpace B := codePremetric S d
  change edist (f x) (f y) ≤ _
  apply le_iInf₂
  intro r h
  induction h with
  | nil x => exact (edist_self (f x)).le
  | sameTreePoint h => exact (chainEDistance_zero_of_tree_same S d (hR _ _ h)).le
  | labelLeg x y => exact (chainEDistance_le_labelCost S d _ _).trans (hc x y)
  | concat _ _ h₁ h₂ => exact (edist_triangle _ _ _).trans (add_le_add h₁ h₂)
  | reverse _ h => simpa only [edist_comm] using h

/-- A surjective relabelling transports the entire localized chain distance.
Injectivity is unnecessary because a common image already identifies the
source tree points. -/
theorem chainEDistance_eq_of_surjective {A B : Type*} {R : A → A → Prop} {S : B → B → Prop}
    {c : A → A → ℝ≥0∞} {d : B → B → ℝ≥0∞} (f : A → B) (hf : Function.Surjective f)
    (hS : ∀ b, S b b) (hR : ∀ x y, R x y ↔ S (f x) (f y))
    (hc : ∀ x y, d (f x) (f y) = c x y) (x y : A) :
    chainEDistance R c x y = chainEDistance S d (f x) (f y) := by
  apply le_antisymm _ (chainEDistance_le_of_mapping f (fun a b => (hR a b).mp) (fun a b => (hc a b).le) x y)
  let g := Function.surjInv hf
  have hfg (b : B) : f (g b) = b := Function.rightInverse_surjInv hf b
  have hIg : ∀ u v, S u v → R (g u) (g v) := by
    intro u v h
    exact (hR _ _).mpr (by rw [hfg,hfg]; exact h)
  have hcg (u v : B) : c (g u) (g v) = d u v := by rw [← hc, hfg,hfg]
  have hX : R x (g (f x)) := (hR _ _).mpr (by rw [hfg]; exact hS _)
  have hY : R (g (f y)) y := (hR _ _).mpr (by rw [hfg]; exact hS _)
  calc
    chainEDistance R c x y ≤ chainEDistance R c (g (f x)) (g (f y)) := by
      let _ : PseudoEMetricSpace A := codePremetric R c
      change edist x y ≤ edist (g (f x)) (g (f y))
      have hX0 : edist x (g (f x)) = 0 := chainEDistance_zero_of_tree_same R c hX
      have hY0 : edist (g (f y)) y = 0 := chainEDistance_zero_of_tree_same R c hY
      simpa only [hX0,hY0,zero_add,add_zero] using edist_triangle4 x (g (f x)) (g (f y)) y
    _ ≤ chainEDistance S d (f x) (f y) := chainEDistance_le_of_mapping g hIg (fun u v => (hcg u v).le) _ _

/-- The same two contour translations are onto the full plane window.
Their only duplication, at time zero, is handled by the tree relation. -/
def planeWindowTime {T a b : ℝ} (hab : a < b) :
    finiteEndWindows T a b → planeEndWindows T a b :=
  fun t => ⟨tangentTime T a t, by
    rw [← image_tangentTime_endWindows hab]
    exact mem_image_of_mem _ t.property⟩

theorem planeWindowTime_surjective {T a b : ℝ} (hab : a < b) :
    Function.Surjective (planeWindowTime (T := T) hab) := by
  rintro ⟨t,ht⟩
  rw [← image_tangentTime_endWindows hab] at ht
  obtain ⟨v,hv,he⟩ := ht
  exact ⟨⟨v,hv⟩,Subtype.ext he⟩

def localFiniteTreeSame (T a b : ℝ) (e : ℝ → ℝ) (u v : finiteEndWindows T a b) : Prop :=
  e u + e v - 2 * finiteLifetimeCovariance e u v = 0

def localPlaneTreeSame (T a b : ℝ) (X : ℝ → ℝ) (u v : planeEndWindows T a b) : Prop :=
  planeTreeSame X u v

def finiteWindowChainEDistance (T a b : ℝ) (e z : ℝ → ℝ)
    (u v : finiteEndWindows T a b) : ℝ≥0∞ :=
  chainEDistance (localFiniteTreeSame T a b e) (fun s t => windowLabelCost T a z s t) u v

def planeWindowChainEDistance (T a b : ℝ) (X Z : ℝ → ℝ)
    (u v : planeEndWindows T a b) : ℝ≥0∞ :=
  chainEDistance (localPlaneTreeSame T a b X) (fun s t => planeCost Z s t) u v

private theorem planeTreeSame_refl (X : ℝ → ℝ) (s : ℝ) : planeTreeSame X s s := by
  unfold planeTreeSame planeLifetimeCovariance planeLifetimeInterval
  rw [ite_eq_left (mul_self_nonneg s)]
  change X s + X s - 2 * sInf (X '' uIcc s s) = 0
  rw [uIcc_self, image_singleton, csInf_singleton]
  ring

/-- Equality of the literal restricted chain infima appearing in
Curien–Le Gall's formulas (10) and (11). -/
theorem windowChainEDistance_match {T a b : ℝ} (hab : a < b) (e z X Z : ℝ → ℝ)
    (hTree : ∀ s t : finiteEndWindows T a b, localFiniteTreeSame T a b e s t ↔
      planeTreeSame X (tangentTime T a s) (tangentTime T a t))
    (hLabel : ∀ t ∈ finiteEndWindows T a b, z t = Z (tangentTime T a t))
    (s t : finiteEndWindows T a b) : finiteWindowChainEDistance T a b e z s t =
    planeWindowChainEDistance T a b X Z (planeWindowTime hab s) (planeWindowTime hab t) :=
  chainEDistance_eq_of_surjective (planeWindowTime hab) (planeWindowTime_surjective hab)
    (fun u => planeTreeSame_refl X u) hTree
    (fun s t => (windowLabelCost_eq_planeCost hab z Z hLabel s.property t.property).symm) s t

end WP.V5.Brownian.TangentCoding
