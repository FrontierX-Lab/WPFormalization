import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenSuperlevel
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.DiscreteSubset

/-! Harmonic critical values are countable, including the case of locally
constant components. Thus the original Green levels are regular almost everywhere. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

open Set Filter Metric InnerProductSpace MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

/-- The two real directional partials recover the full real differential. -/
theorem complex_partial_eq_zero_iff (L : ℂ →L[ℝ] ℝ) :
    (L 1 : ℂ) - Complex.I * (L Complex.I : ℂ) = 0 ↔ L = 0 := by
  constructor
  · intro h
    have h1 : L 1 = 0 := by
      simpa [Complex.sub_re, Complex.mul_re] using congrArg Complex.re h
    have hI : L Complex.I = 0 := by
      simpa [Complex.sub_im, Complex.mul_im] using congrArg Complex.im h
    ext z
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
    rw [hz, map_add, map_smul, map_smul, h1, hI]
    simp
  · rintro rfl
    simp

/-- The actual values at critical points of a harmonic real function on
an open plane domain are countable. An analytic critical germ is either
isolated or locally constant, and the open constant patches separate values. -/
theorem harmonic_critical_values_countable (u : ℂ → ℝ) (D : Set ℂ)
    (hD : IsOpen D) (hu : HarmonicOnNhd u D) :
    (u '' {z ∈ D | fderiv ℝ u z = 0}).Countable := by
  let S := {z ∈ D | fderiv ℝ u z = 0 ∧ ¬(∀ᶠ w in 𝓝 z, u w = u z)}
  let g : ℂ → ℂ := fun z => (fderiv ℝ u z 1 : ℂ) -
    Complex.I * (fderiv ℝ u z Complex.I : ℂ)
  have hg (z : ℂ) : g z = 0 ↔ fderiv ℝ u z = 0 :=
    complex_partial_eq_zero_iff (fderiv ℝ u z)
  have hDisc : IsDiscrete S := isDiscrete_iff_forall_mem_exists_isOpen.mpr fun z hz => by
    rcases (HarmonicAt.analyticAt_complex_partial (hu z hz.1)).eventually_eq_zero_or_eventually_ne_zero with h | h
    · have h' : ∀ᶠ w in 𝓝 z, fderiv ℝ u w = 0 := h.mono fun w hw => (hg w).mp hw
      obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp
        (inter_mem (hD.mem_nhds hz.1) h')
      have hDiff : DifferentiableOn ℝ u (ball z r) := fun w hw =>
        ((hu w (hB hw).1).1.differentiableAt (by norm_num)).differentiableWithinAt
      have hConst : EqOn u (fun _ => u z) (ball z r) := by
        apply isOpen_ball.eqOn_of_fderiv_eq (convex_ball z r).isPreconnected hDiff
          (differentiableOn_const (u z)) _ (mem_ball_self hr) rfl
        intro w hw
        rw [(hB hw).2]
        simp
      have hrB : ∀ᶠ w in 𝓝 z, w ∈ ball z r := ball_mem_nhds z hr
      exact (hz.2.2 (hrB.mono fun _ hw => hConst hw)).elim
    · have hh : ∀ᶠ w in 𝓝[≠] z, g w ≠ 0 := h
      rw [eventually_nhdsWithin_iff] at hh
      obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp hh
      refine ⟨ball z r, isOpen_ball, ?_⟩
      ext w
      constructor
      · rintro ⟨hw, hwS⟩
        by_contra hne
        exact hB hw hne ((hg w).mpr hwS.2.1)
      · rintro rfl
        exact ⟨mem_ball_self hr, hz⟩
  have hCountS : S.Countable := (HereditarilyLindelofSpace.isLindelof S).countable_of_isDiscrete hDisc
  let V := {c : ℝ | (interior (u ⁻¹' {c})).Nonempty}
  let E (c : V) := interior (u ⁻¹' {(c : ℝ)})
  have hDis : Pairwise (fun a b : V => Disjoint (E a) (E b)) := by
    intro a b hab
    refine Set.disjoint_left.mpr fun x hx hy => hab (Subtype.ext ?_)
    have ha : x ∈ u ⁻¹' {a.val} := interior_subset hx
    have hb : x ∈ u ⁻¹' {b.val} := interior_subset hy
    change u x = a.val at ha
    change u x = b.val at hb
    exact ha.symm.trans hb
  let : Countable V := hDis.countable_of_isOpen_disjoint (fun _ => isOpen_interior) fun c => c.property
  have hCountV : V.Countable := countable_coe_iff.mp inferInstance
  refine ((hCountS.image u).union hCountV).mono ?_
  rintro _ ⟨z, ⟨hzD, hzDer⟩, rfl⟩
  by_cases hConst : ∀ᶠ w in 𝓝 z, u w = u z
  · exact Or.inr ⟨z, mem_interior_iff_mem_nhds.mpr hConst⟩
  · exact Or.inl ⟨z, ⟨hzD, hzDer, hConst⟩, rfl⟩

/-- The physical regularity test on the same real lift of the actual
quotient function, away from the pole and on the specified level. -/
def GreenRegularLevel (Γ : Subgroup SL(2, ℝ)) (U : Set (OrbitSurface Γ))
    (o : OrbitSurface Γ) (u : OrbitSurface Γ → ℝ) (t : ℝ) : Prop :=
  ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} → u (OrbitSurface.projection Γ z) = t →
    fderiv ℝ (realComplexLift Γ u) (z : ℂ) ≠ 0

/-- The exceptional values of the exact native Green function are
Lebesgue-null. No smooth coarea theorem or Sard axiom is required for this. -/
theorem actual_green_ae_regular_level
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (U : Set (OrbitSurface Γ)) (hU : IsOpen U)
    (o : OrbitSurface Γ)
    (u : OrbitSurface Γ → ℝ)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ)) :
    ∀ᵐ t : ℝ ∂volume, GreenRegularLevel Γ U o u t := by
  let D := UpperHalfPlane.coe '' (OrbitSurface.projection Γ ⁻¹' (U \ {o}))
  have hD : IsOpen D := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _
    ((hU.sdiff isClosed_singleton).preimage (OrbitSurface.continuous_projection Γ))
  let f := realComplexLift Γ u
  have hf : HarmonicOnNhd f D := by
    rintro _ ⟨z, hz, rfl⟩
    exact hHarmonic z hz
  have hCount := harmonic_critical_values_countable f D hD hf
  have hZero := hCount.measure_zero (volume : Measure ℝ)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hZero] with t ht
  intro z hz htZ hzC
  apply ht
  refine ⟨(z : ℂ), ⟨⟨z, hz, rfl⟩, hzC⟩, ?_⟩
  change realComplexLift Γ u (z : ℂ) = t
  rw [realComplexLift_projection]
  exact htZ

end WP.V5.Local.ConformalWitness.AnchoredHull
