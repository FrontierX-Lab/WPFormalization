import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.OrientedVertexRailFibres
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.TerminalDartDifferential

/-! The terminal cap and the ordinary angular fan satisfy the same
original marked collar conditions, with their genuine radial derivatives. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Metric
open WP.Geometry.CircularSectors WP.Geometry.EuclideanConvexFan

namespace WP.V5.Stage1.GeodesicNeighborhood

/-- The two local rails on every original outgoing ray. Positive-level
fibers coincide exactly at the marked seam of the given successor. -/
structure VertexRailModel {n : ℕ} (a : Fin n → ℝ) where
  rail : Fin n → Bool → (ℝ × ℝ) → ℂ
  continuous (i b) : Continuous (rail i b)
  floor (i b) (s : ℝ) (hs : 0 ≤ s) : rail i b (s,0) = s • unitRay (a i)
  seam (i) (r : ℝ) : rail i true (0,r) = rail (finRotate n i) false (0,r)
  clockwise (i b) (s r : ℝ) (hs : 0 < s) (hr : 0 < r) :
    0 < (if b then 1 else -1 : ℝ) * cross (unitRay (a i)) (rail i b (s,r))
  radial (i b) (s : ℝ) (hs : 0 < s) :
    ∃ L : (ℝ × ℝ) →L[ℝ] ℂ, HasStrictFDerivAt (rail i b) L (s,0) ∧
      0 < (if b then 1 else -1 : ℝ) * cross (unitRay (a i)) (L (0,1))
  away (i j b) (s r l : ℝ) (hs : 0 ≤ s) (hr : 0 < r) (hl : 0 ≤ l) :
    rail i b (s,r) ≠ l • unitRay (a j)
  fibre (i j b c) (s t r q : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 < r) (hq : 0 < q)
      (h : rail i b (s,r) = rail j c (t,q)) :
    r = q ∧ ((i = j ∧ b = c ∧ s = t) ∨
      (s = 0 ∧ t = 0 ∧ ((b = true ∧ c = false ∧ finRotate n i = j) ∨
        (b = false ∧ c = true ∧ finRotate n j = i))))
  cover (S R : ℝ) (hS : 0 < S) (hR : 0 < R) :
    ∃ ε > 0, ∀ z ∈ ball (0 : ℂ) ε, ∃ (i : Fin n) (b : Bool) (s r : ℝ),
      0 ≤ s ∧ s < S ∧ 0 ≤ r ∧ r < R ∧ z = rail i b (s,r)

private theorem orientedVertexRail_eq_affine {n : ℕ}
    (a : Fin n → ℝ) (i : Fin n) (b : Bool) :
    ∃ v : ℂ, ∀ s r : ℝ, orientedVertexRail a i b s r = s • unitRay (a i) + r • v := by
  cases b
  · let k := (finRotate n).symm i
    refine ⟨unitRay ((a k + cyclicSectorEnd a k)/2),fun s r => ?_⟩
    change s • unitRay (cyclicSectorEnd a k) + _ = _
    rw [unitRay_cyclicSectorEnd,(finRotate n).apply_symm_apply]
  · exact ⟨unitRay ((a i + cyclicSectorEnd a i)/2),fun _ _ => rfl⟩

private def ordinaryVertexRailModel {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → ℝ) (hOrd : StrictMono a)
    (hWidth : ∀ i, a i < a ⟨0, by omega⟩ + 2 * Real.pi) : VertexRailModel a where
  rail i b p := orientedVertexRail a i b p.1 p.2
  continuous i b := by
    obtain ⟨v,hv⟩ := orientedVertexRail_eq_affine a i b
    exact ((continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)).congr
      fun p => (hv p.1 p.2).symm
  floor i b s _ := orientedVertexRail_floor a i b s
  seam := orientedVertexRail_seam a
  clockwise i b s r _ hr := orientedVertexRail_transverse hn a hOrd hWidth i b s r hr
  radial i b s _ := by
    obtain ⟨v,hv⟩ := orientedVertexRail_eq_affine a i b
    let L₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (unitRay (a i))
    let L₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v
    let L := L₁ + L₂
    have he : (fun p : ℝ × ℝ => orientedVertexRail a i b p.1 p.2) = L := by
      funext p
      exact hv p.1 p.2
    refine ⟨L,?_,?_⟩
    · rw [he]
      exact L.hasStrictFDerivAt
    · have hVal : L (0,1) = v := by simp [L,L₁,L₂]
      have hPos := orientedVertexRail_transverse hn a hOrd hWidth i b 0 1 zero_lt_one
      simpa only [hVal,hv 0 1,zero_smul,one_smul,zero_add] using hPos
  away i j b _ _ _ hs hr hl := orientedVertexRail_avoids_spine hn a hOrd hWidth i j b hs hr hl
  fibre i j b c _ _ _ _ hs ht hr hq h :=
    orientedVertexRail_fibres hn a hOrd hWidth i j b c hs ht hr hq h
  cover S R hS hR := orientedVertexRails_small_ball hn a hOrd hWidth S R hS hR

private theorem cross_mul_terminal (u v : ℂ) : cross u (u * v) = ‖u‖^2 * v.im := by
  simp only [cross,Complex.mul_re,Complex.mul_im,Complex.sq_norm,Complex.normSq_apply]
  ring

private theorem terminalRail_norm (a : Fin 1 → ℝ) (i : Fin 1) : ‖unitRay (a i)‖ = 1 := by
  rw [unitRay,Complex.norm_exp]
  simp [Complex.mul_re]

private theorem terminalRail_ne_zero (a : Fin 1 → ℝ) (i : Fin 1) : unitRay (a i) ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [terminalRail_norm]; exact one_ne_zero)

private def terminalVertexRailModel (a : Fin 1 → ℝ) : VertexRailModel a where
  rail i b p := unitRay (a i) * terminalDartCap b p.1 p.2
  continuous i b := by
    cases b
    · change Continuous (fun p : ℝ × ℝ => unitRay (a i) *
        (((-Real.sqrt p.1 : ℝ) : ℂ) + p.2 * Complex.I)^2)
      fun_prop
    · change Continuous (fun p : ℝ × ℝ => unitRay (a i) *
        ((Real.sqrt p.1 : ℂ) + p.2 * Complex.I)^2)
      fun_prop
  floor i b s hs := by
    rw [terminalDartCap_floor_and_seam.1 b s hs,Algebra.smul_def, mul_comm]
    rfl
  seam i r := by
    rw [Subsingleton.elim (finRotate 1 i) i, terminalDartCap_floor_and_seam.2 r]
  clockwise i b s r hs hr := by
    rw [cross_mul_terminal,terminalRail_norm,one_pow,one_mul]
    exact terminalDartCap_transverse b s r hs hr
  radial i b s hs := by
    obtain ⟨L,hL,hv⟩ := terminalDartCap_strictDifferential b s hs
    refine ⟨_,hL.const_mul (unitRay (a i)),?_⟩
    change 0 < (if b then 1 else -1 : ℝ) *
      cross (unitRay (a i)) (unitRay (a i) * L (0,1))
    rw [cross_mul_terminal,terminalRail_norm,one_pow,one_mul,hv]
    have hRoot := Real.sqrt_pos.2 hs
    have hIm (c : ℝ) : ((2 : ℂ) * (c : ℂ) * Complex.I).im = 2 * c := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,←Complex.ofReal_mul]
      simp [Complex.mul_im]
    rw [hIm]
    cases b <;> dsimp <;> linarith only [hRoot]
  away i j b s r l _ hr hl := by
    intro he
    have hij : j = i := Subsingleton.elim _ _
    rw [hij,Complex.real_smul,mul_comm (l : ℂ)] at he
    have he' := mul_left_cancel₀ (terminalRail_ne_zero a i) he
    exact terminalDartCap_avoids_spine b s r hr
      ⟨by rw [he',Complex.ofReal_im],by simpa only [he',Complex.ofReal_re] using hl⟩
  fibre i j b c s t r q hs ht hr hq he := by
    have hij : j = i := Subsingleton.elim _ _
    subst j
    have hCap := mul_left_cancel₀ (terminalRail_ne_zero a i) he
    obtain ⟨hst,hrq,hSide⟩ := terminalDartCap_fibres b c hs ht hr hq hCap
    refine ⟨hrq,?_⟩
    rcases hSide with h | h
    · exact Or.inl ⟨rfl,h,hst⟩
    · cases b <;> cases c
      · exact Or.inl ⟨rfl,rfl,hst⟩
      · exact Or.inr ⟨h,hst.symm.trans h,Or.inr ⟨rfl,rfl,Subsingleton.elim _ _⟩⟩
      · exact Or.inr ⟨h,hst.symm.trans h,Or.inl ⟨rfl,rfl,Subsingleton.elim _ _⟩⟩
      · exact Or.inl ⟨rfl,rfl,hst⟩
  cover S R hS hR := by
    let i : Fin 1 := 0
    let u := unitRay (a i)
    have hU : u ≠ 0 := terminalRail_ne_zero a i
    refine ⟨min S (R^2),lt_min hS (sq_pos_of_pos hR),?_⟩
    intro z hz
    have hz' : ‖z/u‖ < min S (R^2) := by
      rw [norm_div,terminalRail_norm,div_one]
      simpa [Metric.mem_ball,dist_eq_norm] using hz
    obtain ⟨b,s,r,hs,hsS,hr,hrR,he⟩ := terminalDartCap_small_ball S R hR (z/u) hz'
    refine ⟨i,b,s,r,hs,hsS,hr,hrR,?_⟩
    rw [he,mul_comm,div_mul_cancel₀ _ hU]

/-- All nonempty sorted original vertex stars have a complete compatible
local rail model. The one-element rotation is the original terminal seam. -/
def actualVertexRailModel {n : ℕ} (hn : 0 < n)
    (a : Fin n → ℝ) (hOrd : StrictMono a)
    (hWidth : ∀ i, a i < a ⟨0,hn⟩ + 2 * Real.pi) : VertexRailModel a := by
  by_cases h : n = 1
  · subst n
    exact terminalVertexRailModel a
  · exact ordinaryVertexRailModel (by omega) a hOrd hWidth

end WP.V5.Stage1.GeodesicNeighborhood
