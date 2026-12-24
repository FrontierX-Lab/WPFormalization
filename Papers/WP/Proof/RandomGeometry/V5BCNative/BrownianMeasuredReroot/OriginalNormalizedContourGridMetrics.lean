import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalNormalizedContourGridReroot

/-! Every pairwise original tree distance at the observed contour times
is a Borel readout of the finite height and adjoining-minimum grid. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped unitInterval

namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.TangentCoding

private theorem originalCovariance_self (e : C(ℝ, ℝ)) (x : ℝ) :
    finiteLifetimeCovariance e x x = e x := by
  change sInf ((e : ℝ → ℝ) '' uIcc x x) = e x
  rw [uIcc_self, image_singleton, csInf_singleton]

private theorem originalCovariance_comm (e : C(ℝ, ℝ)) (x y : ℝ) :
    finiteLifetimeCovariance e x y = finiteLifetimeCovariance e y x := by
  change sInf ((e : ℝ → ℝ) '' uIcc x y) = sInf ((e : ℝ → ℝ) '' uIcc y x)
  rw [uIcc_comm]

private theorem originalCovariance_zero (e : C(ℝ, ℝ))
    (he : e ∈ rootedUnitContourLifetimes) (x : I) :
    finiteLifetimeCovariance e 0 x = 0 := by
  change sInf ((e : ℝ → ℝ) '' uIcc 0 (x : ℝ)) = 0
  rw [uIcc_of_le x.property.1]
  have h0 : (0 : ℝ) ∈ (e : ℝ → ℝ) '' Icc 0 (x : ℝ) :=
    ⟨0, ⟨le_rfl, x.property.1⟩, he.1⟩
  exact le_antisymm (csInf_le (isCompact_Icc.image e.continuous).bddBelow h0)
    (le_csInf ⟨0, h0⟩ fun z hz => by
      rcases hz with ⟨v, hv, rfl⟩
      exact he.2.2 v ⟨hv.1, hv.2.trans x.property.2⟩)

private def contourGridForwardMinimum (n : ℕ) (p : ContourGridAnchorData n)
    (i j : Fin (n + 2)) : ℝ :=
  contourRunningMinimum (n + 1)
    (contourGridHeights n p i, fun k =>
      if i ≤ k.castSucc then p.2.2 k else contourGridHeights n p i) j

private theorem measurable_contourGridHeight (n : ℕ) (i : Fin (n + 2)) :
    Measurable (fun p : ContourGridAnchorData n => contourGridHeights n p i) := by
  refine Fin.cases measurable_fst (fun k => ?_) i
  exact (measurable_pi_apply k).comp measurable_snd.fst

private theorem measurable_contourGridForwardMinimum (n : ℕ) (i j : Fin (n + 2)) :
    Measurable (fun p : ContourGridAnchorData n => contourGridForwardMinimum n p i j) := by
  have hHeight := measurable_contourGridHeight n i
  induction j using Fin.induction with
  | zero => simpa only [contourGridForwardMinimum, contourRunningMinimum_zero] using hHeight
  | succ k ih =>
    simp only [contourGridForwardMinimum, contourRunningMinimum_succ] at ih ⊢
    apply ih.min
    split
    · exact (measurable_pi_apply k).comp measurable_snd.snd
    · exact hHeight

private theorem contourGridHeight_read (n : ℕ) (b : Fin (n + 2) → I) (e : C(ℝ, ℝ))
    (i : Fin (n + 2)) :
    contourGridHeights n (readNormalizedContourGrid n b e) i = e (b i : ℝ) :=
  Fin.cases rfl (fun _ => rfl) i

private theorem contourGridForwardMinimum_read (n : ℕ) (b : Fin (n + 2) → I)
    (hb : Monotone b) (e : C(ℝ, ℝ)) (i j : Fin (n + 2)) :
    contourGridForwardMinimum n (readNormalizedContourGrid n b e) i j =
      if i ≤ j then finiteLifetimeCovariance e (b i : ℝ) (b j : ℝ) else e (b i : ℝ) := by
  induction j using Fin.induction with
  | zero =>
    rw [contourGridForwardMinimum, contourRunningMinimum_zero, contourGridHeight_read]
    split
    · rename_i h
      have hi : i = 0 := le_antisymm h (Fin.zero_le _)
      rw [hi, originalCovariance_self]
    · rfl
  | succ k ih =>
    let p := readNormalizedContourGrid n b e
    change contourRunningMinimum (n + 1)
      (contourGridHeights n p i, fun j => if i ≤ j.castSucc then p.2.2 j
        else contourGridHeights n p i) k.succ = _
    rw [contourRunningMinimum_succ]
    change min (contourGridForwardMinimum n p i k.castSucc)
      (if i ≤ k.castSucc then finiteLifetimeCovariance e (b k.castSucc : ℝ) (b k.succ : ℝ)
        else contourGridHeights n p i) = _
    rw [ih, contourGridHeight_read]
    by_cases h : i ≤ k.castSucc
    · have hOrder : k.castSucc ≤ k.succ := Fin.castSucc_lt_succ.le
      simp only [ite_eq_left h, ite_eq_left (h.trans hOrder)]
      exact (finiteLifetimeCovariance_concat_ordered e (hb h) (hb hOrder)).symm
    · simp only [ite_eq_right h]
      by_cases h' : i ≤ k.succ
      · have hi : i = k.succ := by
          apply Fin.ext
          have hLow : k.castSucc.val < i.val := not_le.mp h
          have hHigh : i.val ≤ k.succ.val := h'
          change k.val < i.val at hLow
          change i.val ≤ k.val + 1 at hHigh
          change i.val = k.val + 1
          omega
        rw [ite_eq_left h', hi, originalCovariance_self, min_self]
      · rw [ite_eq_right h', min_self]

/-- Add the physical time zero before all prescribed anchors. -/
def rootedContourGridTimes (n : ℕ) (b : Fin (n + 2) → I) : Fin (n + 3) → I :=
  Fin.cons 0 b

/-- The original tree pseudodistance read from the anchor grid, with its
initial root adjoined as index zero. -/
def contourGridRootedDistances (n : ℕ) (p : ContourGridAnchorData n) :
    Fin (n + 3) → Fin (n + 3) → ℝ :=
  let d (i j : Fin (n + 2)) := contourGridHeights n p i + contourGridHeights n p j -
    2 * (if i ≤ j then contourGridForwardMinimum n p i j else contourGridForwardMinimum n p j i)
  Fin.cases (Fin.cases 0 (contourGridHeights n p))
    (fun i => Fin.cases (contourGridHeights n p i) (d i))

theorem measurable_contourGridRootedDistances (n : ℕ) :
    Measurable (contourGridRootedDistances n) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  refine Fin.cases ?_ (fun k => ?_) i
  · exact Fin.cases measurable_const (measurable_contourGridHeight n) j
  · refine Fin.cases (measurable_contourGridHeight n k) (fun l => ?_) j
    change Measurable (fun p : ContourGridAnchorData n => contourGridHeights n p k +
      contourGridHeights n p l - 2 *
        (if k ≤ l then contourGridForwardMinimum n p k l
          else contourGridForwardMinimum n p l k))
    refine ((measurable_contourGridHeight n k).add (measurable_contourGridHeight n l)).sub
      (measurable_const.mul ?_)
    split
    · exact measurable_contourGridForwardMinimum n k l
    · exact measurable_contourGridForwardMinimum n l k

/-- On the original continuous path all these matrix entries are the
actual distances between the observations and the actual initial root. -/
theorem contourGridRootedDistances_read (n : ℕ) (b : Fin (n + 2) → I) (hb : Monotone b)
    (e : C(ℝ, ℝ)) (he : e ∈ rootedUnitContourLifetimes) (i j : Fin (n + 3)) :
    contourGridRootedDistances n (readNormalizedContourGrid n b e) i j =
      intervalLabelCost e (rootedContourGridTimes n b i : ℝ)
        (rootedContourGridTimes n b j : ℝ) := by
  refine Fin.cases ?_ (fun k => ?_) i
  · refine Fin.cases ?_ (fun l => ?_) j
    · change 0 = e 0 + e 0 - 2 * finiteLifetimeCovariance e 0 0
      rw [originalCovariance_self]
      ring
    · change contourGridHeights n (readNormalizedContourGrid n b e) l =
        e 0 + e (b l : ℝ) - 2 * finiteLifetimeCovariance e 0 (b l : ℝ)
      rw [contourGridHeight_read, originalCovariance_zero e he, he.1]
      ring
  · refine Fin.cases ?_ (fun l => ?_) j
    · change contourGridHeights n (readNormalizedContourGrid n b e) k =
        e (b k : ℝ) + e 0 - 2 * finiteLifetimeCovariance e (b k : ℝ) 0
      rw [contourGridHeight_read, originalCovariance_comm, originalCovariance_zero e he, he.1]
      ring
    · let p := readNormalizedContourGrid n b e
      change contourGridHeights n p k + contourGridHeights n p l - 2 *
          (if k ≤ l then contourGridForwardMinimum n p k l else contourGridForwardMinimum n p l k) =
        e (b k : ℝ) + e (b l : ℝ) - 2 * finiteLifetimeCovariance e (b k : ℝ) (b l : ℝ)
      rw [contourGridHeight_read, contourGridHeight_read]
      split
      · rename_i h
        rw [contourGridForwardMinimum_read n b hb e, ite_eq_left h]
      · rename_i h
        rw [contourGridForwardMinimum_read n b hb e, ite_eq_left (le_of_not_ge h),
          originalCovariance_comm e (b l : ℝ) (b k : ℝ)]

end WP.V5.Brownian.MeasuredReroot
