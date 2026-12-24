import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.OrientedVertexRails

/-! The written clockwise and counterclockwise rails give precisely the
local quotient identification recorded by the original sorted rotation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Metric
open WP.Geometry.CircularSectors

namespace WP.V5.Stage1.GeodesicNeighborhood

private theorem orientedVertexRail_eq_halfCorner {n : ℕ} (a : Fin n → ℝ)
    (i : Fin n) (b : Bool) (s r : ℝ) :
    orientedVertexRail a i b s r =
      ribbonHalfCorner a (if b then i else (finRotate n).symm i) (!b) s r := by
  cases b <;> rfl

/-- Only the two physical endpoint rails on a rotation seam may agree
at positive width. -/
theorem orientedVertexRail_fibres {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → ℝ) (hOrd : StrictMono a)
    (hWidth : ∀ i, a i < a ⟨0, by omega⟩ + 2 * Real.pi)
    (i j : Fin n) (b c : Bool) {s t r q : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 < r) (hq : 0 < q)
    (he : orientedVertexRail a i b s r = orientedVertexRail a j c t q) :
    r = q ∧ ((i = j ∧ b = c ∧ s = t) ∨
      (s = 0 ∧ t = 0 ∧ ((b = true ∧ c = false ∧ finRotate n i = j) ∨
        (b = false ∧ c = true ∧ finRotate n j = i)))) := by
  rw [orientedVertexRail_eq_halfCorner,orientedVertexRail_eq_halfCorner] at he
  obtain ⟨hIndex,hRad,hSide⟩ := cyclic_ribbon_halfCorner_fibres hn a hOrd hWidth _ _ _ _ hs ht hr hq he
  refine ⟨hRad,?_⟩
  cases b <;> cases c
  · have hIndex : (finRotate n).symm i = (finRotate n).symm j := hIndex
    exact Or.inl ⟨(finRotate n).symm.injective hIndex,rfl,
      hSide.elim (fun h => h.2) (fun hz => hz.1.trans hz.2.symm)⟩
  · have hIndex : (finRotate n).symm i = j := hIndex
    have hNext : finRotate n j = i := hIndex ▸ (finRotate n).apply_symm_apply i
    have hz : s = 0 ∧ t = 0 := hSide.resolve_left (fun h => Bool.noConfusion h.1)
    exact Or.inr ⟨hz.1,hz.2,Or.inr ⟨rfl,rfl,hNext⟩⟩
  · have hIndex : i = (finRotate n).symm j := hIndex
    have hNext : finRotate n i = j := hIndex.symm ▸ (finRotate n).apply_symm_apply j
    have hz : s = 0 ∧ t = 0 := hSide.resolve_left (fun h => Bool.noConfusion h.1)
    exact Or.inr ⟨hz.1,hz.2,Or.inl ⟨rfl,rfl,hNext⟩⟩
  · have hIndex : i = j := hIndex
    exact Or.inl ⟨hIndex,rfl,hSide.elim (fun h => h.2) (fun hz => hz.1.trans hz.2.symm)⟩

theorem orientedVertexRail_avoids_spine {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → ℝ) (hOrd : StrictMono a)
    (hWidth : ∀ i, a i < a ⟨0, by omega⟩ + 2 * Real.pi)
    (i j : Fin n) (b : Bool) {s r l : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (hl : 0 ≤ l) :
    orientedVertexRail a i b s r ≠ l • unitRay (a j) := by
  rw [orientedVertexRail_eq_halfCorner]
  exact cyclic_ribbon_halfCorner_avoids_spine hn a hOrd hWidth _ j _ hs hr hl

theorem orientedVertexRails_small_ball {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → ℝ) (hOrd : StrictMono a)
    (hWidth : ∀ i, a i < a ⟨0, by omega⟩ + 2 * Real.pi)
    (S R : ℝ) (hS : 0 < S) (hR : 0 < R) :
    ∃ ε > 0, ∀ z ∈ ball (0 : ℂ) ε, ∃ (i : Fin n) (b : Bool) (s r : ℝ),
      0 ≤ s ∧ s < S ∧ 0 ≤ r ∧ r < R ∧ z = orientedVertexRail a i b s r := by
  obtain ⟨ε,hε,hBall⟩ := cyclic_ribbon_halfCorners_small_ball hn a hOrd hWidth S R hS hR
  refine ⟨ε,hε,?_⟩
  intro z hz
  obtain ⟨i,b,s,r,hs,hsS,hr,hrR,he⟩ := hBall z hz
  cases b
  · exact ⟨i,true,s,r,hs,hsS,hr,hrR,he⟩
  · refine ⟨finRotate n i,false,s,r,hs,hsS,hr,hrR,?_⟩
    change z = ribbonHalfCorner a ((finRotate n).symm (finRotate n i)) true s r
    rwa [Equiv.symm_apply_apply]

end WP.V5.Stage1.GeodesicNeighborhood
