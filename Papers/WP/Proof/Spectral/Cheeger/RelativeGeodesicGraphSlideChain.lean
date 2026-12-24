import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicChartGraphMotion
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicJointMotion

/-! Finite sequences of actual cut graph slides on the same original
parametrized lift, fixing any already positioned lifts throughout. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  {C : Set ℍ}

/-- Along a finite sequence of supported graph slides, every moved point
uses its own original parameter. Lifted points whose projections avoid
the chosen sheets stay fixed through the whole composite motion. -/
theorem exists_actual_cut_graphSlide_chain_with_cover
    {X : Type*} (n : ℕ) (lift : ℕ → X → ℍ)
    (Ω : ℕ → Set ℍ) (Q : ℕ → ℂ ≃L[ℝ] ℝ × ℝ)
    (a b : ℕ → ℝ) (f g : ℕ → ℝ → ℝ)
    (moved : ℕ → Set X) (xCoord : ℕ → X → ℝ) (fixed : Set ℍ)
    (hChart : ∀ i < n, IsOpen (Ω i) ∧ InjOn (OrbitSurface.projection Γ) (Ω i) ∧
      OrbitSurface.projection Γ '' Ω i ⊆ interior (imageDomain Γ C))
    (hGraphs : ∀ i < n, ContDiff ℝ ∞ (f i) ∧ ContDiff ℝ ∞ (g i) ∧
      EqOn (f i) (g i) (Ioo (a i) (b i))ᶜ ∧
      (Q i).symm '' graphSlideTrack (a i) (b i) (f i) (g i) ⊆ ((↑) : ℍ → ℂ) '' Ω i)
    (hMoved : ∀ i < n, ∀ s ∈ moved i,
      xCoord i s ∈ Icc (a i) (b i) ∧
      lift i s = UpperHalfPlane.ofComplex ((Q i).symm (xCoord i s, f i (xCoord i s))) ∧
      lift (i + 1) s = UpperHalfPlane.ofComplex ((Q i).symm (xCoord i s, g i (xCoord i s))))
    (hUnmoved : ∀ i < n, ∀ s ∉ moved i,
      lift (i + 1) s = lift i s ∧ OrbitSurface.projection Γ (lift i s) ∉ OrbitSurface.projection Γ '' Ω i)
    (hFixed : ∀ i < n, Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' Ω i)) :
    ∃ A : CompactCutIsotopy Γ C,
      (∀ s, A.coverLift (1, lift 0 s) = lift n s) ∧
      (∀ t z, z ∈ fixed → A.map t (OrbitSurface.projection Γ z) = OrbitSurface.projection Γ z) ∧
      ∀ (t : unitInterval) z, z ∈ fixed → A.coverLift (t, z) = z := by
  classical
  have hSteps (i : ℕ) (hi : i < n) :
      ∃ A : CompactCutIsotopy Γ C,
        (∀ s, A.coverLift (1, lift i s) = lift (i + 1) s) ∧
        ∀ t z, z ∈ fixed → A.map t (OrbitSurface.projection Γ z) = OrbitSurface.projection Γ z := by
    obtain ⟨hOpen, hInj, hInside⟩ := hChart i hi
    obtain ⟨hf, hg, hSame, hTrack⟩ := hGraphs i hi
    obtain ⟨A, hOutside, hTrackMove⟩ := exists_actual_cut_graphSlide_with_cover
      Γ (Ω i) hOpen hInj hInside (Q i) (f i) (g i) hf hg hSame hTrack
    refine ⟨A, ?_, fun t z hz => hOutside t _ (disjoint_left.mp (hFixed i hi) (mem_image_of_mem _ hz))⟩
    intro s
    by_cases hs : s ∈ moved i
    · obtain ⟨hx, hFrom, hTo⟩ := hMoved i hi s hs
      rw [hFrom, hTo, hTrackMove 1 (xCoord i s) hx]
      rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, Real.smoothTransition.one, one_mul]
      rw [show f i (xCoord i s) + (g i (xCoord i s) - f i (xCoord i s)) = g i (xCoord i s) by ring]
    · obtain ⟨hSamePoint, hOut⟩ := hUnmoved i hi s hs
      rw [hSamePoint]
      exact A.coverLift_eq_self_of_projected_fixed (lift i s) (fun t => hOutside t.val _ hOut) 1
  choose onStep hStepEnd hStepFixed using hSteps
  let step (i : ℕ) : CompactCutIsotopy Γ C :=
    if hi : i < n then onStep i hi else CompactCutIsotopy.identity
  let I : CompactCutIsotopy Γ C := CompactCutIsotopy.identity
  let A := I.iterate step n
  have hEach (i : ℕ) (t : ℝ) (z : ℍ) (hz : z ∈ fixed) :
      (step i).map t (OrbitSurface.projection Γ z) = OrbitSurface.projection Γ z := by
    by_cases hi : i < n
    · simpa only [step, dite_eq_left hi] using hStepFixed i hi t z hz
    · simpa only [step, dite_eq_right hi] using
        (show I.map t (OrbitSurface.projection Γ z) = OrbitSurface.projection Γ z from rfl)
  have hIterFix (i : ℕ) (t : ℝ) (z : ℍ) (hz : z ∈ fixed) :
      (I.iterate step i).map t (OrbitSurface.projection Γ z) = OrbitSurface.projection Γ z := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change (step i).map t ((I.iterate step i).map t (OrbitSurface.projection Γ z)) = _
      rw [ih, hEach i t z hz]
  refine ⟨A, ?_, hIterFix n, ?_⟩
  · intro s
    let positions (i : ℕ) := lift (min i n) s
    have hStart : I.coverLift (1, lift 0 s) = positions 0 := by
      simpa only [positions, zero_min] using
        I.coverLift_eq_self_of_projected_fixed (lift 0 s) (fun _ => rfl) 1
    have hEnds (i : ℕ) : (step i).coverLift (1, positions i) = positions (i + 1) := by
      by_cases hi : i < n
      · simpa only [step, dite_eq_left hi, positions, min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi)] using hStepEnd i hi s
      · have hni := le_of_not_gt hi
        have hAt : positions i = lift n s := congrArg (fun k => lift k s) (min_eq_right hni)
        have hNext : positions (i + 1) = lift n s :=
          congrArg (fun k => lift k s) (min_eq_right (hni.trans (Nat.le_succ _)))
        simpa only [step, dite_eq_right hi, hAt, hNext] using
          I.coverLift_eq_self_of_projected_fixed (lift n s) (fun _ => rfl) 1
    simpa only [A, positions, min_self] using I.iterated_lift_endpoint step (lift 0 s) positions hStart hEnds n
  · intro t z hz
    exact A.coverLift_eq_self_of_projected_fixed z (fun u => hIterFix n u.val z hz) t

end WP.Spectral.RelativeGeodesic
