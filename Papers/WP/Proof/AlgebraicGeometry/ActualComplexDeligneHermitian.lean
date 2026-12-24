import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneEquivariance

/-! Hermitian geometry of the second determinant difference on the real atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}
variable {Y : ι → Family g n}

namespace Pieces

variable {P : Pieces Y d}

variable {R : P.Pairs} {i j : Index Y} {x : Model d} {K : Set (Model d)}

namespace Cutoffs

variable {J : Type} (U : Cutoffs P J) (R : P.Pairs) (k : DetFrames P)

def detNormSq (i : Index Y) (z : Model d) : ℝ := ∑ᶠ a, detMetricTrace R (U.piece a) i k z

private theorem detActive (a : J) (hx : x ∈ (P i).coordinates.domain)
    (h : detMetricTrace R (U.piece a) i k x ≠ 0) : (U.piece a).active i x := by
  by_contra h'
  apply h
  rw [detTrace_sheets R _ k hx]
  have e (t : P.Sheets i (U.piece a).target x (U.piece a).support) :
      (U.piece a).weight t.1.val = 0 := by
    exact le_antisymm (not_lt.mp (fun ht => h' ⟨t, ht⟩)) ((U.piece a).nonneg _)
  simp only [e, zero_mul, finsum_zero]

theorem detLocal_sum (hx : x ∈ (P i).coordinates.domain) :
    ∃ s : Finset J, (∀ a, (U.piece a).active i x → a ∈ s) ∧
      ∀ᶠ z in 𝓝 x, U.detNormSq R k i z = ∑ a ∈ s, detMetricTrace R (U.piece a) i k z := by
  obtain ⟨s, hs⟩ := U.finite i x hx
  refine ⟨s, hs.self_of_nhds, ?_⟩
  filter_upwards [hs, (P i).coordinates.isOpen.mem_nhds hx] with z hz hz'
  exact finsum_eq_sum_of_support_subset _ fun a ha => hz a (U.detActive R k a hz' ha)

theorem detPositive (hx : x ∈ (P i).coordinates.domain) : 0 < U.detNormSq R k i x := by
  obtain ⟨s, hs, he⟩ := U.detLocal_sum R k hx
  rw [he.self_of_nhds]
  apply Finset.sum_pos' (fun a _ => detMetricTrace_nonneg R (U.piece a) i k hx)
  obtain ⟨a, ha⟩ := U.covers i x hx
  refine ⟨a, hs a ha, ?_⟩
  obtain ⟨t, ht⟩ := ha
  exact detMetricTrace_pos R _ i k hx (toFibre R hx (U.piece a).inside t) ht

theorem detSmooth (i : Index Y) : ContDiffOn ℝ ∞ (U.detNormSq R k i) (P i).coordinates.domain := by
  intro z hz
  obtain ⟨s, _, he⟩ := U.detLocal_sum R k hz
  apply ContDiffAt.contDiffWithinAt
  refine ContDiffAt.congr_of_eventuallyEq ?_ he
  exact ContDiffAt.sum fun a _ => (detMetricTrace_smooth R (U.piece a) i k).contDiffAt
    ((P i).coordinates.isOpen.mem_nhds hz)

def detMetric : Hermitian.Metric (detLine R k) where
  normSq := U.detNormSq R k
  positive _ _ hx := U.detPositive R k hx
  smooth := U.detSmooth R k
  compatible a z hz := by
    unfold detNormSq
    rw [mul_finsum]
    exact finsum_congr fun b => detTrace_compatible (U.piece b) k a hz

def detConnection :
    OpenComplexLineConnection (realDiagram R) (detReal R k) :=
  detChern R k (U.detMetric R k)

end Cutoffs

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
