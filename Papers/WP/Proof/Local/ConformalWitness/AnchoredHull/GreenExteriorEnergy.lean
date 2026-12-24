import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenCoareaSlabs

/-! A positive unit-source Green function with a bounded exterior value
has a uniform finite physical Dirichlet energy there. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

private theorem actual_green_gradient_zero_if_value_zero
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (o : OrbitSurface Γ)
    (u : OrbitSurface Γ → ℝ)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (hPos : ∀ q ∈ U \ {o}, 0 ≤ u q)
    (q : OrbitSurface Γ) (hq : q ∈ U \ {o}) (hZero : u q = 0) :
    greenGradientNorm Γ U o u hHarmonic q = 0 := by
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ q
  have hO : IsOpen (U \ {o}) := hU.sdiff isClosed_singleton
  have hNear : OrbitSurface.projection Γ ⁻¹' (U \ {o}) ∈ 𝓝 z :=
    (OrbitSurface.continuous_projection Γ).continuousAt.preimage_mem_nhds (hO.mem_nhds hq)
  let F := realComplexLift Γ u
  have hf : F (z : ℂ) = 0 := (realComplexLift_projection Γ u z).trans hZero
  have hm : IsLocalMin F (z : ℂ) := by
    filter_upwards [UpperHalfPlane.isOpenEmbedding_coe.isOpenMap.image_mem_nhds hNear]
      with y hy
    obtain ⟨w,hw,rfl⟩ := hy
    change F (z : ℂ) ≤ F (w : ℂ)
    rw [hf]
    change 0 ≤ realComplexLift Γ u (w : ℂ)
    rw [realComplexLift_projection]
    exact hPos _ hw
  exact (greenGradientNorm_zero_iff_projection Γ U o u hHarmonic z hq).2 hm.fderiv_eq_zero

/-- The original physical energy outside a compact neighborhood is bounded
by a fixed upper Green level. The proof exhausts the open positive slab
from below and treats its zero set using the actual derivative. -/
theorem actual_green_exterior_energy_le
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hCompact : IsCompact (closure U))
    (o : OrbitSurface Γ) (ho : o ∈ U) (u : OrbitSurface Γ → ℝ)
    (hCont : ContinuousOn u (closure U \ {o}))
    (hBdy : ∀ q ∈ frontier U, u q = 0) (hPole : Tendsto u (𝓝[≠] o) atTop)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (hUnit : HasGreenUnitSource Γ U o u hHarmonic) (hPos : ∀ q ∈ U \ {o}, 0 ≤ u q)
    (K : Set (OrbitSurface Γ)) (hK : MeasurableSet K)
    (M : ℝ) (hM : 0 < M) (hExterior : ∀ q ∉ K, u q ≤ M) :
    let w := greenGradientNorm Γ U o u hHarmonic
    (∫⁻ q in (U \ {o}) \ K, ENNReal.ofReal (w q ^ 2) ∂OrbitSurface.area Γ) ≤
      ENNReal.ofReal (M + 1) := by
  classical
  let O := U \ {o}
  let E := O \ K
  let w := greenGradientNorm Γ U o u hHarmonic
  let A := OrbitSurface.area Γ
  let f (q : OrbitSurface Γ) := ENNReal.ofReal (w q ^ 2)
  let ν := A.withDensity f
  let b := M + 1
  let B := {q ∈ O | u q ∈ Ioo 0 b}
  let a (m : ℕ) : ℝ := ((m + 1 : ℝ))⁻¹
  let S (m : ℕ) := {q ∈ O | u q ∈ Ioo (a m) b}
  have ha (m : ℕ) : 0 < a m := by dsimp [a]; positivity
  have hab (m : ℕ) : a m ≤ b := by
    have hu : 1 ≤ (m + 1 : ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg m)
    have he := inv_le_inv₀ (by positivity : 0 < (m + 1 : ℝ)) zero_lt_one
    have hh : a m ≤ 1 := by simpa [a] using he.mpr hu
    exact hh.trans (le_add_of_nonneg_left hM.le)
  have hO : IsOpen O := hU.sdiff isClosed_singleton
  have hC : ContinuousOn u O := hCont.mono (sdiff_subset_sdiff_left subset_closure)
  have hS (m : ℕ) : MeasurableSet (S m) := (hC.isOpen_inter_preimage hO isOpen_Ioo).measurableSet
  have hB : MeasurableSet B := (hC.isOpen_inter_preimage hO isOpen_Ioo).measurableSet
  have hE : MeasurableSet E := hO.measurableSet.diff hK
  have hMono : Monotone S := by
    intro m n hmn q hq
    have hmn' : (m + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ hmn
    have hInv : a n ≤ a m := (inv_le_inv₀ (by positivity) (by positivity)).mpr hmn'
    exact ⟨hq.1,hInv.trans_lt hq.2.1,hq.2.2⟩
  have hCover : (⋃ m, S m) = B := by
    ext q
    constructor
    · intro hq
      obtain ⟨m,hm⟩ := mem_iUnion.mp hq
      exact ⟨hm.1,(ha m).trans hm.2.1,hm.2.2⟩
    · intro hq
      obtain ⟨m,hm⟩ := exists_nat_gt ((u q)⁻¹)
      have hp : 0 < u q := hq.2.1
      have hm' : (u q)⁻¹ < (m + 1 : ℝ) := hm.trans (lt_add_one _)
      have hlt : a m < u q := by
        change ((m + 1 : ℝ))⁻¹ < u q
        rw [← one_div, div_lt_iff₀ (by positivity)]
        calc
          1 = (u q)⁻¹ * u q := (inv_mul_cancel₀ hp.ne').symm
          _ < (m + 1 : ℝ) * u q := mul_lt_mul_of_pos_right hm' hp
          _ = _ := mul_comm _ _
      exact mem_iUnion.mpr ⟨m, ⟨hq.1,hlt,hq.2.2⟩⟩
  have hEach (m : ℕ) : ν (S m) ≤ ENNReal.ofReal b := by
    rw [withDensity_apply f (hS m)]
    have hE' := actual_green_gradient_energy_lintegral_slabs Γ U hU hCompact o ho u hCont
      hBdy hPole hHarmonic hUnit (a m) b (ha m) (hab m)
    change (∫⁻ q in S m, f q ∂A) = ENNReal.ofReal (b - a m) at hE'
    rw [hE']
    exact ENNReal.ofReal_le_ofReal (sub_le_self _ (ha m).le)
  have hMass : ν B ≤ ENNReal.ofReal b := by
    rw [← hCover, hMono.measure_iUnion]
    exact iSup_le hEach
  have hCmp : (∫⁻ q in E, f q ∂A) ≤ ∫⁻ q in B, f q ∂A := by
    rw [← lintegral_indicator hE, ← lintegral_indicator hB]
    apply lintegral_mono
    intro q
    by_cases hq : q ∈ E
    · by_cases hb : q ∈ B
      · simp [hq,hb]
      · have hUQ : u q < b := (hExterior q hq.2).trans_lt (lt_add_one M)
        have hN : ¬ 0 < u q := fun hu => hb ⟨hq.1,hu,hUQ⟩
        have hZero : u q = 0 := (le_of_not_gt hN).antisymm (hPos q hq.1)
        have hGrad : w q = 0 :=
          actual_green_gradient_zero_if_value_zero Γ U hU o u hHarmonic hPos q hq.1 hZero
        simp [hq,hb,f,hGrad]
    · simp [hq]
  have hBound : (∫⁻ q in B, f q ∂A) ≤ ENNReal.ofReal b := by
    rw [← withDensity_apply f hB]
    exact hMass
  exact hCmp.trans hBound

end WP.V5.Local.ConformalWitness.AnchoredHull
