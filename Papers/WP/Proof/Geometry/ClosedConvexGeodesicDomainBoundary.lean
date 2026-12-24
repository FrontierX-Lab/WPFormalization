import Papers.WP.Proof.Geometry.SemiIdealBoundary
import Mathlib.Topology.Compactness.Lindelof

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology MeasureTheory

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open Axial WP.Geometry.HyperbolicGaussBonnet

/-- The original ordinary convexity condition, along genuine hyperbolic isometric lines. -/
def GeodesicallyConvex (C : Set ℍ) : Prop :=
  ∀ a : ℝ → ℍ, Isometry a → ∀ s t : ℝ, a s ∈ C → a t ∈ C →
    ∀ r ∈ uIcc s t, a r ∈ C

/-- No corners: the actual frontier locally equals a genuine normalized geodesic line. -/
def LocallyGeodesicBoundary (C : Set ℍ) : Prop :=
  ∀ z ∈ frontier C, ∃ (g : SL(2, ℝ)) (U : Set ℍ),
    IsOpen U ∧ z ∈ U ∧ U ∩ frontier C = U ∩ range (conjugateAxis g)

lemma volume_conjugateAxis (g : SL(2, ℝ)) : volume (range (conjugateAxis g)) = 0 := by
  have he : range (conjugateAxis g) =
      (fun z : ℍ => g⁻¹ • z) ⁻¹' {z : ℍ | z.re = 0} := by
    ext z
    change z ∈ range (conjugateAxis g) ↔ (g⁻¹ • z).re = 0
    rw [← HyperbolicCollar.mem_range_axis_iff]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, by simp only [conjugateAxis, inv_smul_smul]⟩
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      simpa only [conjugateAxis, smul_inv_smul] using congrArg (fun w : ℍ => g • w) ht
  rw [he]
  have hm : MeasurePreserving (fun z : ℍ => g⁻¹ • z) volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ g⁻¹) volume
  exact hm.quasiMeasurePreserving.preimage_null (volume_vertical_line 0)

/-- Nullity concerns the genuine upstairs frontier, not the empty frontier of a subtype universe. -/
theorem frontier_volume_zero (C : Set ℍ) (hgeo : LocallyGeodesicBoundary C) :
    volume (frontier C) = 0 := by
  classical
  choose g U hU hmem hEq using fun z : frontier C => hgeo z z.property
  obtain ⟨T, hT, hcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof (frontier C)).elim_countable_subcover
    U hU (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hmem ⟨z, hz⟩⟩)
  have hsub : frontier C ⊆ ⋃ z ∈ T, range (conjugateAxis (g z)) := by
    intro z hzC
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hzC)
    obtain ⟨hiT, hzU⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hiT, ((hEq i).subset ⟨hzU, hzC⟩).2⟩⟩
  exact measure_mono_null hsub ((measure_biUnion_null_iff hT).mpr
    (fun z _ => volume_conjugateAxis (g z)))

/-- Two distinct points determine the same full genuine geodesic line. -/
lemma geodesicLine_subset_of_two_points (P Q : SL(2, ℝ)) {s t : ℝ} (hst : s ≠ t)
    (hs : conjugateAxis P s ∈ range (conjugateAxis Q))
    (ht : conjugateAxis P t ∈ range (conjugateAxis Q)) :
    range (conjugateAxis P) ⊆ range (conjugateAxis Q) := by
  let M := Q⁻¹ * P
  have hzero (u : ℝ) (hu : conjugateAxis P u ∈ range (conjugateAxis Q)) :
      (M • axis u).re = 0 := by
    obtain ⟨v, hv⟩ := hu
    have he : M • axis u = axis v := by
      have := congrArg (fun w : ℍ => Q⁻¹ • w) hv
      simpa only [conjugateAxis, M, mul_smul, inv_smul_smul] using this.symm
    rw [he, axis_re]
  have hp (u : ℝ) (hu : conjugateAxis P u ∈ range (conjugateAxis Q)) :
      M 0 0 * M 1 0 * Real.exp u ^ 2 + M 0 1 * M 1 1 = 0 := by
    have he : M 0 0 * M 1 0 * Real.exp u + M 0 1 * M 1 1 / Real.exp u = 0 := by
      rw [← HyperbolicCollar.smul_axis_re_div_im, hzero u hu, zero_div]
    have hh := congrArg (fun x : ℝ => x * Real.exp u) he
    simpa only [add_mul, div_mul_cancel₀ _ (Real.exp_ne_zero _), zero_mul, pow_two,
      mul_assoc] using hh
  have hexp : Real.exp s ^ 2 ≠ Real.exp t ^ 2 := by
    intro he
    exact hst (Real.exp_injective ((sq_eq_sq₀ (Real.exp_pos s).le (Real.exp_pos t).le).mp he))
  have hp0 : M 0 0 * M 1 0 = 0 := by
    have hm : (M 0 0 * M 1 0) * (Real.exp s ^ 2 - Real.exp t ^ 2) = 0 := by
      linear_combination hp s hs - hp t ht
    exact (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hexp)
  have hq0 : M 0 1 * M 1 1 = 0 := by simpa only [hp0, zero_mul, zero_add] using hp s hs
  rintro _ ⟨u, rfl⟩
  have hre : (M • axis u).re = 0 := by
    rw [HyperbolicCollar.smul_axis_re, hp0, hq0, zero_mul, zero_add, zero_div]
  obtain ⟨v, hv⟩ := HyperbolicCollar.mem_range_axis_iff _ |>.mpr hre
  refine ⟨v, ?_⟩
  simpa only [conjugateAxis, M, mul_smul, smul_inv_smul] using
    congrArg (fun w : ℍ => Q • w) hv

/-- The closed actual frontier propagates a local geodesic germ to the whole genuine line. -/
theorem complete_geodesic_boundary (C : Set ℍ) (hgeo : LocallyGeodesicBoundary C) :
    ∀ z ∈ frontier C, ∃ a : ℝ → ℍ,
      Isometry a ∧ z ∈ range a ∧ range a ⊆ frontier C := by
  intro z hz
  obtain ⟨P, U₀, hU₀, hzU₀, hEq₀⟩ := hgeo z hz
  have hzline : z ∈ range (conjugateAxis P) := ((hEq₀).subset ⟨hzU₀, hz⟩).2
  let a := conjugateAxis P
  let S := a ⁻¹' frontier C
  let T := interior S
  have ha : Continuous a := (isometry_conjugateAxis P).continuous
  have hS : IsClosed S := isClosed_frontier.preimage ha
  have hT : IsClosed T := by
    apply isClosed_of_closure_subset
    intro t ht
    have htf : a t ∈ frontier C := (closure_minimal interior_subset hS) ht
    obtain ⟨Q, U, hU, htU, hEq⟩ := hgeo (a t) htf
    have hV : IsOpen (a ⁻¹' U) := hU.preimage ha
    obtain ⟨s, hsV, hsT⟩ := mem_closure_iff.mp ht (a ⁻¹' U) hV htU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_interior.inter hV) s ⟨hsT, hsV⟩
    let r := s + ε / 2
    have hr : r ∈ T ∩ (a ⁻¹' U) := by
      apply hball
      change |s + ε / 2 - s| < ε
      rw [show s + ε / 2 - s = ε / 2 by ring, abs_of_pos (by positivity)]
      linarith
    have hsr : s ≠ r := by dsimp only [r]; linarith
    have hsline : a s ∈ range (conjugateAxis Q) :=
      ((hEq).subset ⟨hsV, (show s ∈ S from interior_subset hsT)⟩).2
    have hrline : a r ∈ range (conjugateAxis Q) :=
      ((hEq).subset ⟨hr.2, (show r ∈ S from interior_subset hr.1)⟩).2
    have hline := geodesicLine_subset_of_two_points P Q hsr hsline hrline
    have hsub : a ⁻¹' U ⊆ S := by
      intro u hu
      exact ((hEq).symm.subset ⟨hu, hline (mem_range_self u)⟩).2
    exact interior_maximal hsub hV htU
  have hne : T.Nonempty := by
    obtain ⟨t, ht⟩ := hzline
    have hV : IsOpen (a ⁻¹' U₀) := hU₀.preimage ha
    have hsub : a ⁻¹' U₀ ⊆ S := by
      intro u hu
      exact ((hEq₀).symm.subset ⟨hu, mem_range_self u⟩).2
    refine ⟨t, interior_maximal hsub hV ?_⟩
    change conjugateAxis P t ∈ U₀
    rw [ht]
    exact hzU₀
  have hTall : T = univ := (IsClopen.eq_univ ⟨hT, isOpen_interior⟩ hne)
  refine ⟨a, isometry_conjugateAxis P, hzline, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (show t ∈ S from interior_subset (show t ∈ T by rw [hTall]; exact mem_univ t))

end WP.Geometry.HyperbolicModel.ConvexDomain
