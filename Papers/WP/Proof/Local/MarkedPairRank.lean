import Papers.WP.Proof.Local.MarkedPairTail
import Papers.WP.Proof.Local.MarkedSpatialIndex

/-! Pair tail at arbitrary ranks chosen measurably from the marked word. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder


def armLength (w : Word) (i j : ℕ) : ℝ :=
  ((ranked w i).length - shared (ranked w i) (ranked w j) : ℕ)

def pairGood (D : ℕ) (a b B : ℝ) (i j : Word → ℕ) : Set Word :=
  {w | ∃ s : MarkedSpatialShape, s.code = w ∧
    originalOrdinaryMarkedWordLaw {s.code} ≠ 0 ∧ s.code ∉ badPrefix 1 D a ∧
    s.code ∉ badPrefix 23 D b ∧
    (∀ u ∈ s.cylinder.rankPaths, u.length ≤ D) ∧
    armLength w (i w) (j w) ≤ B ∧ armLength w (j w) (i w) ≤ B}

def rankGap (i j : Word → ℕ) (t : FiniteTree) :=
  let w := ordinaryMarkedWordReadout t
  (ordinarySpatialCoordinates t).2.2 (i w) - (ordinarySpatialCoordinates t).2.2 (j w)

theorem pair_tail_word {N D : ℕ} (hn : 0 < N)
    {a b R L : ℝ} (hR : 1 ≤ R) (ha : a ≤ L * R ^ 2) (hb : b ≤ L * R ^ 2)
    {x : ℝ} (hx : 0 < x) (i j : Word → ℕ)
    {w : Word} (hw : w ∈ pairGood D a b (L * R ^ 2) i j) :
    let μ := ChildLaw.conditionedChild N
    let A := {t | ordinaryMarkedWordReadout t = w}
    μ ({t | x ≤ |R⁻¹ * rankGap i j t|} ∩ A) ≤ μ A * (2 * armRate L (x/2)) := by
  intro μ A
  obtain ⟨s,he,hs,h₁,h₂,hD,hi,hj⟩ := hw
  have hu := s.ranked_mem (i w)
  have hv := s.ranked_mem (j w)
  rw [he] at hu hv
  have h := pair_tail hs hn h₁ h₂ hu hv (hD _ hu) (hD _ hv) hR ha hb hi hj hx
  dsimp only at h
  rw [he] at h
  refine le_trans (measure_mono_ae ?_) h
  filter_upwards [ae_actual_shape N] with t ht
  obtain ⟨⟨u,rfl⟩,_⟩ := ht
  rintro ⟨hgap,hw'⟩
  refine ⟨?_,hw'⟩
  change ordinaryMarkedWordReadout u.val.val = w at hw'
  have hm := ranked_label u s (hw'.trans he.symm)
  simp only [rankGap,Set.mem_ofPred,hm,hw'] at hgap
  exact hgap

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
