import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FixedCellKernelTransfer
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalKernelOperator

/-! The compact transition uses the actual measured restriction from the
original quotient, with its exact extension adjoint and Green kernel. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory InnerProductSpace
open scoped ComplexConjugate

namespace WP.V5.Spectral.SchulzeExact

/-- The measured compact transition band has a contractive restriction
on the original physical Hilbert space. Its adjoint is supported on the
very same original band. -/
theorem exists_measured_compact_band_operator {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    (B : Set Y) (hB : MeasurableSet B) (q : X → Y) (hq : MeasurePreserving q μ (ν.restrict B)) :
    ∃ V : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ, ‖V‖ ≤ 1 ∧
      (∀ f : Lp ℂ 2 ν, V f =ᵐ[μ] f ∘ q) ∧
      ∀ g : Lp ℂ 2 μ, ∀ᵐ x ∂ν, x ∉ B → V.adjoint g x = 0 := by
  obtain ⟨I,hI⟩ := exists_fixed_cell_zero_extension ν B hB
  let E : Lp ℂ 2 (ν.restrict B) →ₗᵢ[ℂ] Lp ℂ 2 μ :=
    Lp.compMeasurePreservingₗᵢ ℂ q hq
  let V := E.toContinuousLinearMap.comp I.toContinuousLinearMap.adjoint
  refine ⟨V,?_,?_,?_⟩
  · calc
      _ ≤ ‖E.toContinuousLinearMap‖ * ‖I.toContinuousLinearMap.adjoint‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 := by
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact (mul_le_mul E.norm_toContinuousLinearMap_le I.norm_toContinuousLinearMap_le
          (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · intro f
    have hR := fixed_cell_zero_extension_adjoint_readout ν B hB I hI f
    exact (Lp.coeFn_compMeasurePreserving (I.toContinuousLinearMap.adjoint f) hq).trans
      (hq.quasiMeasurePreserving.ae hR)
  · intro g
    have hAdj : V.adjoint g = I (E.toContinuousLinearMap.adjoint g) := by
      simp only [V,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
        ContinuousLinearMap.comp_apply,LinearIsometry.coe_toContinuousLinearMap]
    rw [hAdj]
    filter_upwards [hI (E.toContinuousLinearMap.adjoint g)] with x hx hxB
    rw [hx,indicator_of_notMem hxB]

/-- On a true one-to-one measured period the restriction is onto, so
its original adjoint is an isometry on the fixed physical band. -/
theorem measured_compact_band_adjoint_isometry {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    (B : Set Y) (hB : MeasurableSet B) (q : X → Y) (hq : MeasurePreserving q μ (ν.restrict B))
    (S : Set X) (hS : S.Nonempty) (hFull : ∀ᵐ x ∂μ, x ∈ S)
    (hEmb : MeasurableEmbedding (fun x : S => q x.val))
    (V : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ) (hV : ∀ f : Lp ℂ 2 ν, V f =ᵐ[μ] f ∘ q) :
    Isometry V.adjoint := by
  let : Nonempty S := hS.to_subtype
  let i : Y → X := Subtype.val ∘ hEmb.invFun
  have hi : Measurable i := measurable_subtype_coe.comp hEmb.measurable_invFun
  have hLeft : i ∘ q =ᵐ[μ] id := hFull.mono fun x hx =>
    congrArg Subtype.val (hEmb.leftInverse_invFun ⟨x,hx⟩)
  have hMP : MeasurePreserving i (ν.restrict B) μ := by
    refine ⟨hi,?_⟩
    rw [← hq.map_eq,Measure.map_map hi hq.measurable,Measure.map_congr hLeft,Measure.map_id]
  obtain ⟨I,hI⟩ := exists_fixed_cell_zero_extension ν B hB
  let E : Lp ℂ 2 (ν.restrict B) →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ q hq
  let e : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 (ν.restrict B) := Lp.compMeasurePreservingₗᵢ ℂ i hMP
  have heR (f : Lp ℂ 2 μ) : E (e f) = f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (e f) hq,
      hq.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f hMP),hLeft] with x hx hy hxy
    change E (e f) x = f x
    change E (e f) x = e f (q x) at hx
    change e f (q x) = f (i (q x)) at hy
    rw [hx,hy]
    exact congrArg (fun a : X => f a) hxy
  have hAdj (f : Lp ℂ 2 μ) : E.toContinuousLinearMap.adjoint f = e f := by
    have hEq := congrArg (fun R : Lp ℂ 2 (ν.restrict B) →L[ℂ] Lp ℂ 2 (ν.restrict B) => R (e f))
      E.adjoint_comp_self
    change E.toContinuousLinearMap.adjoint (E (e f)) = e f at hEq
    rw [heR] at hEq
    exact hEq
  have hV' : V = E.toContinuousLinearMap.comp I.toContinuousLinearMap.adjoint := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    exact (hV f).trans ((Lp.coeFn_compMeasurePreserving (I.toContinuousLinearMap.adjoint f) hq).trans
      (hq.quasiMeasurePreserving.ae (fixed_cell_zero_extension_adjoint_readout ν B hB I hI f))).symm
  have h : (V.adjoint : Lp ℂ 2 μ → Lp ℂ 2 ν) = I ∘ e := by
    funext f
    rw [hV',ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint]
    change I (E.toContinuousLinearMap.adjoint f) = I (e f)
    rw [hAdj]
  rw [h]
  exact I.isometry.comp e.isometry

/-- The restriction adjoints of two disjoint physical transition bands
are orthogonal in the original Hilbert space. -/
theorem inner_measured_compact_band_adjoints_eq_zero {X Y Q : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Q]
    (μ : Measure X) (ν : Measure Y) (ρ : Measure Q) (B C : Set Q) (hBC : Disjoint B C)
    (V : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 μ) (W : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ν)
    (hV : ∀ f : Lp ℂ 2 μ, ∀ᵐ x ∂ρ, x ∉ B → V.adjoint f x = 0)
    (hW : ∀ f : Lp ℂ 2 ν, ∀ᵐ x ∂ρ, x ∉ C → W.adjoint f x = 0)
    (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) : inner ℂ (V.adjoint f) (W.adjoint g) = 0 := by
  rw [MeasureTheory.L2.inner_def,← integral_zero Q ℂ]
  apply integral_congr_ae
  filter_upwards [hV f,hW g] with x hx hy
  by_cases h : x ∈ B
  · rw [hy (fun hc => Set.disjoint_left.mp hBC h hc),inner_zero_right]
  · rw [hx h,inner_zero_left]

/-- Restricting a true Green kernel on the left and applying the right
physical restriction adjoint gives exactly its measured compact-cell
kernel, without a boundary smoothness premise on the band data. -/
theorem measured_compact_band_kernel_readout {X Y Q : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Q]
    (μ : Measure X) (ν : Measure Y) (ρ : Measure Q)
    (p : X → Q) (q : Y → Q) (B C : Set Q) (hP : MeasurePreserving p μ (ρ.restrict B))
    (hQ : MeasurePreserving q ν (ρ.restrict C))
    (V : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 μ) (W : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ν)
    (hV : ∀ f : Lp ℂ 2 ρ, V f =ᵐ[μ] f ∘ p) (hW : ∀ f : Lp ℂ 2 ρ, W f =ᵐ[ν] f ∘ q)
    (A : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) (K : Q → Q → ℂ)
    (hRow : ∀ x, MemLp (fun y => conj (K x y)) 2 ρ)
    (hA : ∀ f : Lp ℂ 2 ρ, A f =ᵐ[ρ] fun x => ∫ y, K x y * f y ∂ρ) :
    ∀ f : Lp ℂ 2 ν, V (A (W.adjoint f)) =ᵐ[μ]
      fun x => ∫ y, K (p x) (q y) * f y ∂ν := by
  intro f
  have hpQ : Measure.QuasiMeasurePreserving p μ ρ :=
    hP.quasiMeasurePreserving.mono_right Measure.restrict_le_self.absolutelyContinuous
  filter_upwards [hV (A (W.adjoint f)),hpQ.ae (hA (W.adjoint f))] with x hx h
  rw [hx,Function.comp_apply,h]
  let k := (hRow (p x)).toLp (fun y => conj (K (p x) y))
  change (∫ y, K (p x) y * W.adjoint f y ∂ρ) = _
  calc
    _ = inner ℂ k (W.adjoint f) := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(hRow (p x)).coeFn_toLp] with y hy
      change k y = conj (K (p x) y) at hy
      rw [hy]
      simp [RCLike.inner_apply,mul_comm]
    _ = inner ℂ (W k) f := W.adjoint_inner_right k f
    _ = _ := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      have hqQ : Measure.QuasiMeasurePreserving q ν ρ :=
        hQ.quasiMeasurePreserving.mono_right Measure.restrict_le_self.absolutelyContinuous
      filter_upwards [hW k,hqQ.ae (hRow (p x)).coeFn_toLp] with y hy hky
      change k (q y) = conj (K (p x) (q y)) at hky
      rw [hy,Function.comp_apply,hky]
      simp [RCLike.inner_apply,mul_comm]

end WP.V5.Spectral.SchulzeExact
