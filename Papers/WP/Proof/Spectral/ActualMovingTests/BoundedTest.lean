import Papers.WP.Proof.Spectral.ActualMovingTests.CoreTest
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace WP.V5.Spectral.ActualMovingTests
open Set Filter
open WP.V5.Task2.CriticalMoving

/-- The source's compact-or-constant-tail alternatives imply an actual
uniform scalar bound on the nonnegative φ argument. No family estimate field. -/
lemma positive_test_bounded (φ : ℝ → ℝ) (hφ : ContinuousOn φ (Ici 0))
    (htail : HasCompactSupport φ ∨ ∃ T V : ℝ, ∀ t : ℝ, T≤t → φ t=V) :
    ∃ M : ℝ, 0<M ∧ ∀ t : ℝ, 0≤t → |φ t|≤M := by
  have htail' : ∃ T V : ℝ, ∀ t : ℝ, T≤t → φ t=V := by
    rcases htail with hs | hs
    · obtain ⟨T,hT⟩ := (show IsCompact (tsupport φ) from hs).bddAbove
      refine ⟨T+1,0,?_⟩
      intro t ht
      by_contra hh
      have hm : t ∈ tsupport φ := subset_tsupport φ (show t∈Function.support φ from hh)
      have hle := hT hm
      linarith
    · exact hs
  obtain ⟨T,V,hV⟩ := htail'
  let A : ℝ := max T 0
  have hc : ContinuousOn (fun t : ℝ => |φ t|) (Icc 0 A) :=
    (hφ.mono (fun _ h => h.1)).abs
  obtain ⟨U,hU⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  let M : ℝ := max (max U |V|) 0+1
  have hM : 0<M := by dsimp [M];linarith [le_max_right (max U |V|) 0]
  refine ⟨M,hM,?_⟩
  intro t ht
  by_cases hta : t≤A
  · have hu : |φ t|≤U := hU ⟨t,⟨ht,hta⟩,rfl⟩
    exact hu.trans (by dsimp [M];linarith [le_max_left U |V|,le_max_left (max U |V|) 0])
  · have htT : T≤t := (le_max_left T 0).trans (le_of_not_ge hta)
    rw [hV t htT]
    dsimp [M]
    linarith [le_max_right U |V|,le_max_left (max U |V|) 0]

/-- Actual r=0 source bound, uniform in the ORIGINAL c range, derived
from the source's ordinary scalar test assumptions on this same φ. -/
lemma coreXi_uniform_order_zero (b : HuangMultiplier) (φ : ℝ → ℝ)
    (hφ : ContinuousOn φ (Ici 0))
    (htail : HasCompactSupport φ ∨ ∃ T V : ℝ, ∀ t : ℝ, T≤t → φ t=V) :
    ∃ M : ℝ, 0<M ∧ ∀ c ∈ Ioc (0:ℝ) 1, ∀ x ∈ Icc 0 b.endpoint,
      |coreXi b φ c x|≤M := by
  obtain ⟨M,hM,hbound⟩ := positive_test_bounded φ hφ htail
  exact ⟨M,hM,fun c hc x hx => coreXi_abs_le b φ c M hM.le hbound hx⟩

#print axioms positive_test_bounded
#print axioms coreXi_uniform_order_zero
end WP.V5.Spectral.ActualMovingTests
