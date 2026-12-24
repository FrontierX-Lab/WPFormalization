import Papers.WP.Proof.Spectral.RegularizedOrbitalTail.CoreTail

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open scoped BigOperators MatrixGroups UpperHalfPlane Topology ENNReal
namespace WP.V5.Stage1.OrbitalGaussian
open Set MeasureTheory WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicCollar
open WP.External.HyperbolicPacking

/-- Literal actual unoriented thin-core catalogue, ALL positive repetitions. -/
def actualShortCoreHeatTail (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ≠⊤) (chi : ℝ→ℝ) (z : ℂ) : ℂ :=
  ∑gamma∈shortCoreClasses Γ hf, ∑'n : ℕ,cutoffHeatRepetition (Classes.length Γ gamma) chi z n

/-- The entire actual short-core contribution has a Gaussian long-repetition
tail uniform in the surface and its systole. Only ordinary actual geometry
and a numerical cutoff are premises; the constants precede every group. -/
theorem actual_short_core_heat_tail (K : Set ℂ) (hK : IsCompact K)
    (hKre : ∀z∈K,0<z.re) :
    ∃C c : ℝ,0<C ∧ 0<c ∧ ∀(Γ : Subgroup SL(2, ℝ))
      [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ≠⊤)
      (B : ℝ),2≤B → ∀chi : ℝ→ℝ,(∀u : ℝ,0≤chi u ∧ chi u≤1) →
      (∀u : ℝ,0≤u → u≤B → chi u=1) → ∀z∈K,
        (∀gamma∈shortCoreClasses Γ hf,
          Summable (cutoffHeatRepetition (Classes.length Γ gamma) chi z)) ∧
        ‖actualShortCoreHeatTail Γ hf chi z‖≤
          C*(OrbitSurface.area Γ univ).toReal*Real.exp (-c*B^2) := by
  obtain ⟨C0,c0,hC0,hc0,hkernel⟩:=geodesicHeatKernel_uniform_gaussian K hK hKre
  let U : ℝ := (C0/Real.sinh 1)*(Real.sqrt (Real.pi/(c0/2))/2)
  let D : ℝ := 4/Real.cosh epsilon
  have hD : 0<D := standard_collar_area_lower_pos epsilon
  have hU : 0<U := by
    dsimp [U]
    exact mul_pos (div_pos hC0 (Real.sinh_pos_iff.mpr (by norm_num)))
      (half_pos (Real.sqrt_pos.mpr (div_pos Real.pi_pos (half_pos hc0))))
  refine ⟨U/D,c0/2,div_pos hU hD,half_pos hc0,?_⟩
  intro Γ _ _ hf B hB chi hchi hone z hz
  have hrep (gamma : Classes.Primitive Γ) :=
    cutoffHeatRepetition_summable_tail (Classes.length Γ gamma) B C0 c0
      (Classes.length_pos Γ gamma) hB hC0 hc0 chi hchi hone z (hkernel z hz)
  refine ⟨fun gamma _=>(hrep gamma).1,?_⟩
  have hcard : ((shortCoreClasses Γ hf).card : ℝ)≤(OrbitSurface.area Γ univ).toReal/D :=
    (le_div_iff₀ hD).mpr (shortCoreClasses_card_area_bound Γ hf)
  calc
    ‖actualShortCoreHeatTail Γ hf chi z‖ ≤
        ∑gamma∈shortCoreClasses Γ hf,‖∑'n : ℕ,cutoffHeatRepetition (Classes.length Γ gamma) chi z n‖ :=
      norm_sum_le _ _
    _ ≤ ∑_gamma∈shortCoreClasses Γ hf,U*Real.exp (-(c0/2)*B^2) :=
      Finset.sum_le_sum (fun gamma _=>(hrep gamma).2)
    _ = ((shortCoreClasses Γ hf).card : ℝ)*(U*Real.exp (-(c0/2)*B^2)) := by
      simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ((OrbitSurface.area Γ univ).toReal/D)*(U*Real.exp (-(c0/2)*B^2)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

end WP.V5.Stage1.OrbitalGaussian
