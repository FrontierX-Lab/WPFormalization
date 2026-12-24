import Papers.WP.Proof.Spectral.Huang.AmbientSource.ActualBorelQuotientMultiplier
import Papers.WP.Proof.Spectral.Huang.AmbientSource.ActualSourceEigenbasis
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.NativeSpectrumPoint

/-! Finite energy-fibre disintegration of the original exceptional trace,
using the original complete positive subquarter lists and the same
geometric retention on the same quotient. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w d

namespace WP.V5.AmbientSpectral
open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral WP.V5.Spectral.DetectorProof WP.V5.Spectral.HuangContinuous
open WP.V5.Spectral.ActualMeanCorrection WP.V5.Spectral.MultiplierProperties
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open Set Filter MeasureTheory
open WP.V5.Spectral.FullMultiplicity WP.V5.AmbientMultiplicity
open WP.V5.Stage1.SupercriticalActualRates
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal CStarAlgebra ComplexConjugate BigOperators

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

local notation "Surface" => BorderedGeometry.surface (AmbientRealization.model A g n X)
local notation "Area" => QuotientSurface.area Surface
local notation "Γ" => SL2Lift.group (sourceLift W g n hs X)
local notation "NativeL2" => ActualPDE.L2Space Γ
local notation "U" => sourceNativeL2Equiv Surface (hc g n X) (sourceLift W g n hs X)

variable {δ : Type d} [MeasurableSpace δ] [MeasurableSingletonClass δ] [Countable δ]
  (modes : δ → SourceTraceEigenmode A B W g n hs X)
  (b : HuangBump) (hModes : ∀ j, (modes j).2.val ≠ 0)

local notation "Index" => δ ⊕ (Fin n × ℝ)
local notation "SpectralMeasure" => normalizedFullSpectralMeasure (δ := δ) n
local notation "Energy" => sourceTraceEnergy A B W g n hs X modes
variable (S : SpectralGeometry H) (RH : AmbientSpectralRealization A S)
  (hGraph : SourceGraphCertificates W)

include RH in
private theorem source_subquarter_energy_listed (e : ActualOperator.LowEnergy)
    (he : 0 < e.val)
    (v : PartialSpectral.eigenspace (ActualOperator.laplacian Γ (hGraph g n hs X)) e.val)
    (hv : v.val ≠ 0) : ∃ j : SubquarterIndex S X, indexEnergy S X j = e := by
  let A₀ := ActualOperator.laplacian Γ (hGraph g n hs X)
  let _ : FiniteDimensional ℂ (PartialSpectral.eigenspace A₀ e.val) :=
    WP.V5.AmbientMultiplicity.actual_eigenspace_finite A S RH B W hGraph g n hs X e.val he e.property.2
  let _ : Nontrivial (PartialSpectral.eigenspace A₀ e.val) :=
    nontrivial_of_ne v 0 (fun h => hv (congrArg Subtype.val h))
  have hPos : 0 < Module.finrank ℂ (PartialSpectral.eigenspace A₀ e.val) := Module.finrank_pos
  change 0 < Module.finrank ℂ (PartialSpectral.eigenspace
    (ActualOperator.laplacian Γ (hGraph g n hs X)) e.val) at hPos
  rw [WP.V5.AmbientMultiplicity.actual_eigenspace_finrank_eq_exact_count A S RH B W hGraph g n hs X e.val he e.property.2] at hPos
  have hNonempty := Nat.card_pos_iff.mp hPos |>.1
  obtain ⟨j⟩ := hNonempty
  let j' : SubquarterIndex S X := ⟨j.val,e.val,j.property,e.property.2⟩
  exact ⟨j',indexEnergy_eq S X j' e j.property⟩

variable (J : ActualPDE.L2Space (sourceLift W g n hs X).group →ₗᵢ[ℂ]
    Lp ℂ 2 (normalizedFullSpectralMeasure (δ := δ) n))

include hGraph hModes in
/-- Each positive spectral energy retains precisely the sum of the
physical masses of the original orthonormal modes at that energy. -/
theorem actual_retained_positive_eigenspace_mass
    (hn : 1 ≤ n) (L : ℝ) (hL : 0 ≤ L) (Q : ℕ)
    (E : SourceEisensteinSections A B W g n hs X)
    (u : δ → ActualPDE.Surface (sourceLift W g n hs X).group → ℂ)
    (hE : ∀ j r, Continuous (actualEisensteinOnSource A B W g n hs X E j r))
    (hIdent : EisensteinIdentification Γ ((W.typeData g n hs).sourceCusps X).atlas E)
    (hU : ∀ j, Measurable (u j))
    (hu : ∀ j, u j =ᵐ[ActualPDE.surfaceArea Γ] ((modes j).2.val : ActualPDE.Surface Γ → ℂ))
    (hBruin : NativeBruinHeightExpansion A B W g n hs X modes E u b 1)
    (hRcoeff : ∀ x : NativeL2,
      ((J (actualHuangNativeShiftedInverse A B W g n hs X hn x) : Lp ℂ 2 SpectralMeasure) : Index → ℂ)
        =ᵐ[SpectralMeasure] fun t : Index =>
          (((1 + Energy t)⁻¹ : ℝ) : ℂ) * (((J x : Lp ℂ 2 SpectralMeasure) : Index → ℂ) t))
    (hNative :
      let cut := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) (truncationHeight_ge_one L Q hL)
      ∀ v : Lp ℂ 2 Area, ((J ((U).symm (cut v)) : Lp ℂ 2 SpectralMeasure) : Index → ℂ) =ᵐ[SpectralMeasure]
        fun t => ∫ y, ((U).symm (cut v)) y *
          conj (nativeBruinCoefficientMode A B W g n hs X E u t y) ∂(ActualPDE.surfaceArea Γ))
    (e : ActualOperator.LowEnergy) (he : 0 < e.val)
    {ι : Type*} [Countable ι] (basis : HilbertBasis ι ℂ (Lp ℂ 2 Area)) :
    let Y := truncationHeight L Q
    let hY := truncationHeight_ge_one L Q hL
    let C := sourceTraceColumn A B W g n hs X modes E hE Y hY
    let f := fun t : Index => if Energy t = e.val then ‖C t‖^2 else 0
    Integrable f SpectralMeasure ∧
      (∫ t, f t ∂SpectralMeasure) = ∑' j : ExactIndex S X e.val,
        ∫ p in truncation A B W g n hs X Y,
          Complex.normSq (RH.eigenfunction g n X j.val p) ∂Area := by
  dsimp only
  let Y := truncationHeight L Q
  let hY := truncationHeight_ge_one L Q hL
  let C := sourceTraceColumn A B W g n hs X modes E hE Y hY
  let _ : Finite (ExactIndex S X e.val) := exactIndex_finite A S RH X e.val e.property.2
  let _ : Fintype (ExactIndex S X e.val) := Fintype.ofFinite _
  obtain ⟨eb,hBasis⟩ := actual_listed_eigenspace_orthonormalBasis A B W g n hs X S RH hGraph
    e.val he e.property.2
  obtain ⟨hInt,hMass⟩ := actual_energy_spectral_mass_on_cut A B W g n hs X modes b hModes
    J hn L hL Q E u hE hIdent hU hu hBruin hRcoeff hNative e.val he.le e.property.2 basis eb
  let w (t : Index) := (if Energy t = e.val then (1 : ℝ) else 0)*‖C t‖^2
  have hInt' : Integrable w SpectralMeasure := hInt
  have hMass' : (∫ t, w t ∂SpectralMeasure) =
      ∑ j : ExactIndex S X e.val, ‖actualTruncationCutoff A B W g n hs X Y hY
        (U (eb j : NativeL2))‖^2 := hMass
  have hEq : w = fun t => if Energy t = e.val then ‖C t‖^2 else 0 := by
    funext t
    dsimp only [w]
    split_ifs <;> simp
  rw [hEq] at hInt' hMass'
  refine ⟨hInt',hMass'.trans ?_⟩
  rw [tsum_fintype]
  apply Finset.sum_congr rfl
  intro j _
  rw [hBasis j]
  exact actual_truncation_cutoff_exactVector_norm_sq A B W g n hs X S RH e.val j Y hY

include hGraph hModes in
/-- All original retained positive subquarter mass, weighted by any
function of the energy, is the same finite sum over the full original
indexed spectrum, with each multiplicity retained. -/
theorem actual_retained_positive_spectral_mass_eq_indexed
    (hn : 1 ≤ n) (L : ℝ) (hL : 0 ≤ L) (Q : ℕ)
    (E : SourceEisensteinSections A B W g n hs X)
    (u : δ → ActualPDE.Surface (sourceLift W g n hs X).group → ℂ)
    (hE : ∀ j r, Continuous (actualEisensteinOnSource A B W g n hs X E j r))
    (hIdent : EisensteinIdentification Γ ((W.typeData g n hs).sourceCusps X).atlas E)
    (hU : ∀ j, Measurable (u j))
    (hu : ∀ j, u j =ᵐ[ActualPDE.surfaceArea Γ] ((modes j).2.val : ActualPDE.Surface Γ → ℂ))
    (hBruin : NativeBruinHeightExpansion A B W g n hs X modes E u b 1)
    (hRcoeff : ∀ x : NativeL2,
      ((J (actualHuangNativeShiftedInverse A B W g n hs X hn x) : Lp ℂ 2 SpectralMeasure) : Index → ℂ)
        =ᵐ[SpectralMeasure] fun t : Index =>
          (((1 + Energy t)⁻¹ : ℝ) : ℂ) * (((J x : Lp ℂ 2 SpectralMeasure) : Index → ℂ) t))
    (hNative :
      let cut := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) (truncationHeight_ge_one L Q hL)
      ∀ v : Lp ℂ 2 Area, ((J ((U).symm (cut v)) : Lp ℂ 2 SpectralMeasure) : Index → ℂ) =ᵐ[SpectralMeasure]
        fun t => ∫ y, ((U).symm (cut v)) y *
          conj (nativeBruinCoefficientMode A B W g n hs X E u t y) ∂(ActualPDE.surfaceArea Γ))
    (weight : ℝ → ℝ)
    {ι : Type*} [Countable ι] (basis : HilbertBasis ι ℂ (Lp ℂ 2 Area)) :
    let Y := truncationHeight L Q
    let hY := truncationHeight_ge_one L Q hL
    let C := sourceTraceColumn A B W g n hs X modes E hE Y hY
    let f := fun t : Index => if 0 < Energy t ∧ Energy t < 1/4 then weight (Energy t) * ‖C t‖^2 else 0
    Integrable f SpectralMeasure ∧
      (∫ t, f t ∂SpectralMeasure) = ∑' j : SubquarterIndex S X,
        weight (indexEnergy S X j).val * ∫ p in truncation A B W g n hs X Y,
          Complex.normSq (RH.eigenfunction g n X j.val p) ∂Area := by
  classical
  dsimp only
  let Y := truncationHeight L Q
  let hY := truncationHeight_ge_one L Q hL
  let C := sourceTraceColumn A B W g n hs X modes E hE Y hY
  let mass (j : ℕ) := ∫ p in truncation A B W g n hs X Y,
    Complex.normSq (RH.eigenfunction g n X j p) ∂Area
  let _ : Finite (SubquarterIndex S X) := source_subquarter_index_finite W hGraph S RH hs X
  let _ : Fintype (SubquarterIndex S X) := Fintype.ofFinite _
  let energies : Finset ActualOperator.LowEnergy := Finset.univ.image (indexEnergy S X)
  let F (e : ActualOperator.LowEnergy) (t : Index) := if Energy t = e.val then ‖C t‖^2 else 0
  let f (t : Index) := if 0 < Energy t ∧ Energy t < 1/4 then weight (Energy t)*‖C t‖^2 else 0
  have hPos (e : ActualOperator.LowEnergy) (he : e ∈ energies) : 0 < e.val := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
    exact indexEnergy_positive S X j
  have hFind (t : Index) (ht : 0 < Energy t ∧ Energy t < 1/4) :
      ∃ e ∈ energies, e.val = Energy t := by
    cases t with
    | inl j =>
      let e : ActualOperator.LowEnergy := ⟨(modes j).1,ht.1.le,ht.2⟩
      obtain ⟨i,hi⟩ := source_subquarter_energy_listed A B W g n hs X S RH hGraph e ht.1
        (modes j).2 (hModes j)
      exact ⟨e,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩,rfl⟩
    | inr j =>
      have h := ht.2
      change (1/4 : ℝ)+j.2^2 < 1/4 at h
      nlinarith [sq_nonneg j.2]
  have hPartition : f = fun t => ∑ e ∈ energies, weight e.val * F e t := by
    funext t
    dsimp only [f]
    by_cases ht : 0 < Energy t ∧ Energy t < 1/4
    · obtain ⟨e,he,hEq⟩ := hFind t ht
      rw [ite_eq_left ht,Finset.sum_eq_single_of_mem e he]
      · simp only [F,ite_eq_left hEq.symm,hEq]
      · intro y _ hne
        have hy : Energy t ≠ y.val := fun h => hne (Subtype.ext (h.symm.trans hEq.symm))
        simp only [F,ite_eq_right hy,mul_zero]
    · rw [ite_eq_right ht]
      symm
      apply Finset.sum_eq_zero
      intro e he
      have hne : Energy t ≠ e.val := fun h => ht ⟨h.symm ▸ hPos e he,h.symm ▸ e.property.2⟩
      simp only [F,ite_eq_right hne,mul_zero]
  have hF (e : ActualOperator.LowEnergy) (he : e ∈ energies) :
      Integrable (F e) SpectralMeasure ∧ (∫ t, F e t ∂SpectralMeasure) =
        ∑' j : ExactIndex S X e.val, mass j.val :=
    actual_retained_positive_eigenspace_mass A B W g n hs X modes b hModes S RH hGraph
      J hn L hL Q E u hE hIdent hU hu hBruin hRcoeff hNative e (hPos e he) basis
  have hInt (e : ActualOperator.LowEnergy) (he : e ∈ energies) :
      Integrable (fun t => weight e.val * F e t) SpectralMeasure :=
    (hF e he).1.const_mul _
  change Integrable f SpectralMeasure ∧ (∫ t, f t ∂SpectralMeasure) =
    ∑' j : SubquarterIndex S X, weight (indexEnergy S X j).val * mass j.val
  refine ⟨hPartition.symm ▸ integrable_finsetSum energies hInt,?_⟩
  calc
    _ = ∑ e ∈ energies, weight e.val * (∫ t, F e t ∂SpectralMeasure) := by
      rw [hPartition,integral_finsetSum energies hInt]
      simp_rw [integral_const_mul]
    _ = ∑ e ∈ energies, ∑ j ∈ Finset.univ with indexEnergy S X j = e,
        weight (indexEnergy S X j).val * mass j.val := by
      apply Finset.sum_congr rfl
      intro e he
      let _ : Finite (ExactIndex S X e.val) := exactIndex_finite A S RH X e.val e.property.2
      let _ : Fintype (ExactIndex S X e.val) := Fintype.ofFinite _
      let eqv := indexFiberEquiv S X e
      let fibreFintype : Fintype ((indexEnergy S X) ⁻¹' {e}) := Fintype.ofFinite _
      let _ := fibreFintype
      rw [(hF e he).2,tsum_fintype,Finset.mul_sum]
      rw [← eqv.sum_comp (fun j : ExactIndex S X e.val => weight e.val * mass j.val)]
      change (∑ j : ((indexEnergy S X) ⁻¹' {e}), weight e.val * mass j.val.val) = _
      rw [← Finset.sum_subtype (p := fun j : SubquarterIndex S X => j ∈ (indexEnergy S X) ⁻¹' {e})
        (F := fibreFintype) (Finset.univ.filter fun j => indexEnergy S X j = e) (by simp)
        (fun j => weight e.val * mass j.val)]
      exact Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2])
    _ = ∑ j : SubquarterIndex S X, weight (indexEnergy S X j).val * mass j.val :=
      Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image_of_mem _ hj) _
    _ = _ := (tsum_fintype _).symm

end WP.V5.AmbientSpectral
