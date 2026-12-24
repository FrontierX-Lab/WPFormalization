import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedHermitianMetric
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Saturation of an open core of a cutoff by marked isomorphisms
is open. The saturation of its compact half-level is relatively closed. -/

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

theorem cutoff_at (P : Pieces Y d) (i : Index Y) (x : Model d)
    {U : Set (Model d)} (h : U ∈ 𝓝 x) (hs : U ⊆ (P i).coordinates.domain) :
    ∃ u : Cutoff P, u.target = i ∧ u.support ⊆ U ∧ u.weight x = 1 := by
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  let b : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hb : b x = 1 :=
    b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  refine ⟨⟨i, Metric.closedBall x r, isCompact_closedBall _ _, hsub.trans hs,
    b, b.contDiff, fun _ => b.nonneg, ?_⟩, rfl, hsub, hb⟩
  intro z hz
  exact Metric.mem_closedBall.mpr (le_of_not_ge fun he => hz (b.zero_of_le_dist he))

namespace Cutoff

variable (u : Cutoff P)

def meets (i : Index Y) (x : Model d) (c : ℝ) : Prop :=
  ∃ y ∈ u.support, c < u.weight y ∧ Nonempty (P.curve i x ⟶ P.curve u.target y)

def high (i : Index Y) (x : Model d) : Prop :=
  ∃ y ∈ u.support, 1 / 2 ≤ u.weight y ∧ Nonempty (P.curve i x ⟶ P.curve u.target y)

theorem active_iff : u.active i x ↔ u.meets i x 0 := by
  constructor
  · rintro ⟨⟨⟨y, hy⟩, a⟩, ha⟩
    exact ⟨y, hy, ha, ⟨a⟩⟩
  · rintro ⟨y, hy, ha, ⟨a⟩⟩
    exact ⟨⟨⟨y, hy⟩, a⟩, ha⟩

theorem high_of_meets (h : u.meets i x (1 / 2)) : u.high i x := by
  obtain ⟨y, hy, he, ha⟩ := h
  exact ⟨y, hy, he.le, ha⟩

theorem active_of_high (h : u.high i x) : u.active i x := by
  obtain ⟨y, hy, he, ha⟩ := h
  exact u.active_iff.mpr ⟨y, hy, lt_of_lt_of_le (by norm_num) he, ha⟩

theorem high_transfer {y : Model d} (a : P.curve j y ⟶ P.curve i x)
    (h : u.high i x) : u.high j y := by
  obtain ⟨z, hz, he, ⟨b⟩⟩ := h
  exact ⟨z, hz, he, ⟨a ≫ b⟩⟩

theorem active_transfer {y : Model d} (a : P.curve j y ⟶ P.curve i x)
    (h : u.active i x) : u.active j y := by
  obtain ⟨z, hz, he, ⟨b⟩⟩ := u.active_iff.mp h
  exact u.active_iff.mpr ⟨z, hz, he, ⟨a ≫ b⟩⟩

variable (R : P.Pairs)

include R in
theorem meets_open {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ (P i).coordinates.domain)
    (h : u.meets i x c) : ∀ᶠ z in 𝓝 x, u.meets i z c := by
  obtain ⟨y, hy, he, ⟨a⟩⟩ := h
  let v : Fibre R i u.target x u.support := toFibre R hx u.inside ⟨⟨y, hy⟩, a⟩
  let A := germ hx u.inside v
  have ht : Tendsto (fun z => u.weight (A.arrow z)) (𝓝 x) (𝓝 (u.weight y)) :=
    (u.smooth.continuous.tendsto _).comp A.tends
  filter_upwards [ht.eventually (lt_mem_nhds he), A.side, A.lift.projects] with z hz hv hv'
  have hs : A.arrow z ∈ u.support := u.supported _ (hc.trans_lt hz).ne'
  obtain ⟨e, _⟩ := exists_iso_of_point hv.1 hv.2.1 hv' hv.2.2
  exact ⟨_, hs, hz, ⟨e⟩⟩

include R in
theorem high_closed (hx : x ∈ (P i).coordinates.domain) (h : ¬u.high i x) :
    ∀ᶠ z in 𝓝 x, ¬u.high i z := by
  let K := u.support ∩ {y | 1 / 2 ≤ u.weight y}
  have hc : IsCompact K := u.compact.inter_right
    (isClosed_le continuous_const u.smooth.continuous)
  have hk : K ⊆ (P u.target).coordinates.domain := Set.inter_subset_left.trans u.inside
  filter_upwards [branches_cover R hx hc hk, (P i).coordinates.isOpen.mem_nhds hx] with z hz hz'
  rintro ⟨y, hy, he, ⟨a⟩⟩
  let b := toFibre R hz' hk ⟨⟨y, hy, he⟩, a⟩
  obtain ⟨v, _⟩ := hz _ b.property
  obtain ⟨e, _⟩ := exists_iso_of_point hx (hk v.property.1) v.property.2.1 v.property.2.2
  exact h ⟨_, v.property.1.1, v.property.1.2, ⟨e⟩⟩

end Cutoff

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
