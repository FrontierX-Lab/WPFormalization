import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MovingSquaredCoreGlue
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.Objects

/-! The exact three original end cutoffs give joint continuity of the
compact squared multiplier in fixed physical lifts. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel

/-- The literal marked observer is also one at the actual core wall,
as continuity preserves its constant value on the whole physical exterior. -/
theorem actual_marked_cutoff_one_at_core_wall (s : ℝ≥0) (C : Set ℍ)
    (χ : OrbitSurface (sourceGroup s) → ℝ) (hχ : Continuous χ)
    (hOut : ∀ x ∉ C, χ (OrbitSurface.projection (sourceGroup s) x) = 1)
    (x : ℍ) (hWall : x ∉ interior C) : χ (OrbitSurface.projection (sourceGroup s) x) = 1 := by
  let P := OrbitSurface.projection (sourceGroup s)
  have hClosed : IsClosed {x : ℍ | χ (P x) = 1} :=
    isClosed_eq (hχ.comp (OrbitSurface.continuous_projection (sourceGroup s))) continuous_const
  have hx : x ∈ closure Cᶜ := by rw [closure_compl]; exact hWall
  exact closure_minimal (fun x hx => hOut x hx) hClosed hx

/-- The ordinary cusp cutoffs have their joint distance readouts on all
local lifts. The marked one has the same readout on the retained core,
and its plateau vanishes the compact multiplier across the moving wall. -/
theorem continuousOn_literal_compact_partition_square
    (S : Set ℝ≥0) (K : Set ℍ) (U V : Set (ℝ≥0 × ℍ)) (hU : IsOpen U) (hV : IsOpen V)
    (θ : (s : ℝ≥0) → OrbitSurface (sourceGroup s) → ℝ)
    (χ : (s : ℝ≥0) → Fin 3 → OrbitSurface (sourceGroup s) → ℝ)
    (F : Fin 3 → ℝ≥0 × ℍ → ℝ) (hF : ∀ i, ContinuousOn (F i) (S ×ˢ K))
    (hSqu : ∀ s ∈ S, ∀ q, θ s q ^ 2 + ∑ i, χ s i q ^ 2 = 1)
    (hNonneg : ∀ i p, p ∈ S ×ˢ K → 0 ≤ F i p)
    (hOrd : ∀ i : Fin 2, ∀ p ∈ S ×ˢ K,
      F i.castSucc p = (χ p.1 i.castSucc (OrbitSurface.projection (sourceGroup p.1) p.2)) ^ 2)
    (hMarked : ∀ p ∈ S ×ˢ K, p ∉ V →
      F (Fin.last 2) p = (χ p.1 (Fin.last 2) (OrbitSurface.projection (sourceGroup p.1) p.2)) ^ 2)
    (hInt : ∀ p ∈ S ×ˢ K, p ∈ U → p ∉ V)
    (hExt : ∀ p ∈ S ×ˢ K, p ∈ V → θ p.1 (OrbitSurface.projection (sourceGroup p.1) p.2) = 0)
    (hWall : ∀ p ∈ S ×ˢ K, p ∉ U → p ∉ V → F (Fin.last 2) p = 1) :
    ContinuousOn (fun p : ℝ≥0 × ℍ => (θ p.1 (OrbitSurface.projection (sourceGroup p.1) p.2))^2)
      (S ×ˢ K) := by
  let D := S ×ˢ K
  let c (p : ℝ≥0 × ℍ) := (θ p.1 (OrbitSurface.projection (sourceGroup p.1) p.2))^2
  let E (p : ℝ≥0 × ℍ) := max 0 (1 - ∑ i, F i p)
  have hSum : ContinuousOn (fun p => ∑ i, F i p) D := continuousOn_finsetSum _ (fun i _ => hF i)
  have hE : ContinuousOn E D :=
    (show ContinuousOn (fun _ => (0 : ℝ)) D from continuousOn_const).sup (continuousOn_const.sub hSum)
  have hEq (p : ℝ≥0 × ℍ) (hp : p ∈ D) (hpV : p ∉ V) : c p = E p := by
    have hId : (∑ i, F i p) = ∑ i, χ p.1 i (OrbitSurface.projection (sourceGroup p.1) p.2)^2 := by
      apply Finset.sum_congr rfl
      intro i _
      fin_cases i
      · exact hOrd 0 p hp
      · exact hOrd 1 p hp
      · exact hMarked p hp hpV
    have h := hSqu p.1 hp.1 (OrbitSurface.projection (sourceGroup p.1) p.2)
    have h' : 1 - ∑ i, F i p = c p := by rw [hId]; dsimp only [c]; linarith only [h]
    change c p = max 0 (1 - ∑ i, F i p)
    rw [h',max_eq_right (sq_nonneg _)]
  refine continuousOn_moving_squared_core D U V hU hV c E hE ?_ ?_ ?_ ?_
  · intro p hp
    refine ⟨sq_nonneg _,?_⟩
    by_cases h : p ∈ V
    · simp only [c,hExt p hp h,zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact le_max_left _ _
    · exact (hEq p hp h).le
  · intro p hp
    exact hEq p hp.1 (hInt p hp.1 hp.2)
  · intro p hp
    simp only [c,hExt p hp.1 hp.2,zero_pow (by decide : (2 : ℕ) ≠ 0)]
  · intro p hp hU' hV'
    have hBound : F (Fin.last 2) p ≤ ∑ i, F i p :=
      Finset.single_le_sum (fun i _ => hNonneg i p hp) (Finset.mem_univ _)
    rw [hWall p hp hU' hV'] at hBound
    exact max_eq_left (sub_nonpos.mpr hBound)

end WP.V5.Spectral.SchulzeExact
