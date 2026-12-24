import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedMetricEquivariance

/-! Hermitian metrics and real Chern connections for the genuine marked
cotangent lines from a locally finite covering by compact cutoffs. -/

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

def Cutoff.active (u : Cutoff P) (i : Index Y) (z : Model d) : Prop :=
  ∃ t : P.Sheets i u.target z u.support, 0 < u.weight t.1.val

structure Cutoffs (P : Pieces Y d) (J : Type) where
  piece : J → Cutoff P
  covers : ∀ i z, z ∈ (P i).coordinates.domain → ∃ a, (piece a).active i z
  finite : ∀ i x, x ∈ (P i).coordinates.domain →
    ∃ s : Finset J, ∀ᶠ z in 𝓝 x, ∀ a, (piece a).active i z → a ∈ s

namespace Cutoffs

variable {J : Type} (U : Cutoffs P J) (R : P.Pairs) (k : Fin n)

def normSq (i : Index Y) (z : Model d) : ℝ := ∑ᶠ a, metricTrace R (U.piece a) i k z

private theorem active (a : J) (hx : x ∈ (P i).coordinates.domain)
    (h : metricTrace R (U.piece a) i k x ≠ 0) : (U.piece a).active i x := by
  by_contra h'
  apply h
  rw [trace_sheets R _ k hx]
  have e (t : P.Sheets i (U.piece a).target x (U.piece a).support) :
      (U.piece a).weight t.1.val = 0 := by
    exact le_antisymm (not_lt.mp (fun ht => h' ⟨t, ht⟩)) ((U.piece a).nonneg _)
  simp only [e, zero_mul, finsum_zero]

theorem local_sum (hx : x ∈ (P i).coordinates.domain) :
    ∃ s : Finset J, (∀ a, (U.piece a).active i x → a ∈ s) ∧
      ∀ᶠ z in 𝓝 x, U.normSq R k i z = ∑ a ∈ s, metricTrace R (U.piece a) i k z := by
  obtain ⟨s, hs⟩ := U.finite i x hx
  refine ⟨s, hs.self_of_nhds, ?_⟩
  filter_upwards [hs, (P i).coordinates.isOpen.mem_nhds hx] with z hz hz'
  exact finsum_eq_sum_of_support_subset _ fun a ha => hz a (U.active R k a hz' ha)

theorem positive (hx : x ∈ (P i).coordinates.domain) : 0 < U.normSq R k i x := by
  obtain ⟨s, hs, he⟩ := U.local_sum R k hx
  rw [he.self_of_nhds]
  apply Finset.sum_pos' (fun a _ => metricTrace_nonneg R (U.piece a) i k hx)
  obtain ⟨a, ha⟩ := U.covers i x hx
  refine ⟨a, hs a ha, ?_⟩
  obtain ⟨t, ht⟩ := ha
  exact metricTrace_pos R _ i k hx (toFibre R hx (U.piece a).inside t) ht

theorem smooth (i : Index Y) : ContDiffOn ℝ ∞ (U.normSq R k i) (P i).coordinates.domain := by
  intro z hz
  obtain ⟨s, _, he⟩ := U.local_sum R k hz
  apply ContDiffAt.contDiffWithinAt
  refine ContDiffAt.congr_of_eventuallyEq ?_ he
  exact ContDiffAt.sum fun a _ => (metricTrace_smooth R (U.piece a) i k).contDiffAt
    ((P i).coordinates.isOpen.mem_nhds hz)

variable [∀ i, LocallyOfFiniteType (Y i).ground]

def metric : Hermitian.Metric (line R k) where
  normSq := U.normSq R k
  positive _ _ hx := U.positive R k hx
  smooth := U.smooth R k
  compatible a z hz := by
    unfold normSq
    rw [mul_finsum]
    exact finsum_congr fun b => trace_compatible (U.piece b) k a hz

def connection :
    OpenComplexLineConnection (realDiagram R) ((realMarked R).line k (realFrames R k)) :=
  chern R k (U.metric R k)

end Cutoffs

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
