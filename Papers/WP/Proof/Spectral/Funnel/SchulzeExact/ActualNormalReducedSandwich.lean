import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualNormalReducedData
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ReducedLocalizedResolventTrace
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CutoffResolventIdentities
import Papers.WP.Proof.Spectral.OperatorFormCore.NonnegativeGraphShiftedInverse

/-! The same actual negative inverse controls the original normalized
reduced resolvent at all spectral parameters, including its removed pole. -/

noncomputable section
set_option autoImplicit false

open Filter Set InnerProductSpace ContinuousLinearMap
open scoped MatrixGroups UpperHalfPlane NNReal Topology ComplexConjugate

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.Spectral.OperatorFormCore
open WP.V5.Spectral.ModelZeta WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Stage1.FunnelSmoothFamily WP.V5.Stage1.GoodPantsLowerCount
open WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
open WP.V5.Spectral.FunnelSmallSpectrumProof (mem_eigenspace_iff)

/-- The fixed genuine inverse at the negative spectral parameter `-1`. -/
def normalSourceReferenceInverse (F : NormalSourceFamily) (s : ℝ≥0) :
    normalSourceHilbert F s →L[ℂ] normalSourceHilbert F s :=
  partialResolvent (normalSourceOperator F s) (-1)

/-- The fixed original negative inverse is self-adjoint, a contraction,
and a two-sided inverse on the genuine closed graph. -/
theorem normalSourceReferenceInverse_spec (F : NormalSourceFamily) (s : ℝ≥0) :
    let A := normalSourceOperator F s
    let S := normalSourceReferenceInverse F s
    IsSelfAdjoint S ∧ ‖S‖ ≤ 1 ∧ IsResolventAt A (-1) ∧
    (∀ x : A.domain, S (A x + (x : normalSourceHilbert F s)) = (x : normalSourceHilbert F s)) ∧
    ∀ y, ∃ hy : S y ∈ A.domain, A ⟨S y,hy⟩ + S y = y := by
  dsimp only
  let _ := F.discrete s
  let _ := F.free s
  let A := normalSourceOperator F s
  let H := normalSourceHilbert F s
  let S := normalSourceReferenceInverse F s
  have hSelf := ActualOperator.laplacian_selfAdjoint (sourceGroup s) (F.graph s)
  have hClosed := ActualOperator.laplacian_isClosed (sourceGroup s) (F.graph s)
  have hPos := ActualOperator.laplacian_nonnegative (sourceGroup s) (F.graph s)
  obtain ⟨V,hVr,hVl,hV,_⟩ := nonnegative_selfAdjoint_graph_shiftedInverse A hSelf hClosed hPos
  have hW (y : H) : ∃ hy : V y ∈ A.domain, A ⟨V y,hy⟩ - (-1 : ℂ) • V y = y := by
    obtain ⟨hy,he⟩ := hVr y
    exact ⟨hy,by simpa only [neg_smul,one_smul,sub_neg_eq_add] using he⟩
  have hRes : IsResolventAt A (-1) := ⟨V,hW,fun x => by
    simpa only [neg_smul,one_smul,sub_neg_eq_add] using hVl x⟩
  have hSV : S = V := by
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨hy,hEq⟩ := hW y
    have h := partialResolvent_left A (-1) hRes ⟨V y,hy⟩
    rw [hEq] at h
    exact h
  have hNorm : ‖V‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro y
    simpa only [neg_neg,div_one,one_mul] using
      negative_resolvent_apply_bound A hPos (-1) (by norm_num) V
        (fun x => by simpa only [Complex.ofReal_neg,Complex.ofReal_one] using hW x) y
  change IsSelfAdjoint S ∧ ‖S‖ ≤ 1 ∧ IsResolventAt A (-1) ∧
    (∀ x : A.domain, S (A x + (x : H)) = (x : H)) ∧
    ∀ y, ∃ hy : S y ∈ A.domain, A ⟨S y,hy⟩ + S y = y
  rw [hSV]
  exact ⟨hV,hNorm,hRes,hVl,hVr⟩

/-- The regular bounded middle operator for the original shifted sandwich. -/
def normalSourceReducedMiddle (F : NormalSourceFamily) (s : ℝ≥0) (z : ℂ) :
    normalSourceHilbert F s →L[ℂ] normalSourceHilbert F s :=
  let δ := z * (1 - z) + 1
  δ • 1 + δ^2 • normalSourceReducedResolvent F s z -
    (((modelEnergy s.val : ℝ) : ℂ) + 1 + δ) • normalSourcePoleProjection F s

/-- The pole-free resolvent difference has two copies of the original
negative inverse. Density extends this precise identity over the pole. -/
theorem normal_source_reduced_fixed_inverse_sandwich (F : NormalSourceFamily) (s : ℝ≥0)
    (z : ℂ) (hz : z ∈ rightHalfPlane (1 / 2)) :
    let S := normalSourceReferenceInverse F s
    normalSourceReducedResolvent F s z - S =
      S.comp ((normalSourceReducedMiddle F s z).comp S) := by
  dsimp only
  let _ := F.discrete s
  let _ := F.free s
  let A := normalSourceOperator F s
  let H := normalSourceHilbert F s
  let S := normalSourceReferenceInverse F s
  let P := normalSourcePoleProjection F s
  let Q := normalSourceReducedResolvent F s
  let v := modelEnergy s.val
  let a : ℂ := (v : ℂ)+1
  obtain ⟨hS,_,hRes,hSl,hSr⟩ := normalSourceReferenceInverse_spec F s
  obtain ⟨hP,hPmem,_,hQ,hQP⟩ := normalSourceReducedResolvent_spec F s
  have hv : 0 ≤ v := by
    rcases lt_or_eq_of_le s.property with hp | h₀
    · exact (modelEnergy_positive s.val hp).le
    · change 0 ≤ modelEnergy s.val
      rw [← h₀,modelEnergy_at_zero]
  have ha : a ≠ 0 := by
    rw [show a = ((v+1 : ℝ) : ℂ) by simp [a]]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hc : conj (a⁻¹) = a⁻¹ := by
    rw [show a⁻¹ = (((v+1)⁻¹ : ℝ) : ℂ) by simp [a],Complex.conj_ofReal]
  have hSP (x : H) : S (P x) = a⁻¹ • P x := by
    obtain ⟨hDom,hEig⟩ := (mem_eigenspace_iff A v (P x)).mp (hPmem x)
    have h := hSl ⟨P x,hDom⟩
    change S (A ⟨P x,hDom⟩ + P x) = P x at h
    rw [hEig,show (v : ℂ) • P x + P x = a • P x by simp [a,add_smul],map_smul] at h
    have h1 := congrArg (fun u : H => a⁻¹ • u) h
    simpa only [smul_smul,inv_mul_cancel₀ ha,one_smul] using h1
  have hPS (x : H) : P (S x) = a⁻¹ • P x := by
    apply ext_inner_left ℂ
    intro y
    have hSA : S.adjoint = S := hS.adjoint_eq
    have hPA : P.adjoint = P := hP.adjoint_eq
    calc
      _ = inner ℂ (P y) (S x) := by rw [← adjoint_inner_left,hPA]
      _ = inner ℂ (S (P y)) x := by rw [← adjoint_inner_left,hSA]
      _ = _ := by
        rw [hSP,inner_smul_left,inner_smul_right]
        change conj (a⁻¹) * inner ℂ (P y) x = a⁻¹ * inner ℂ y (P x)
        rw [hc,← adjoint_inner_left,hPA]
  have hSPS (x : H) : S (P (S x)) = (((v : ℂ) - (-1))^2)⁻¹ • P x := by
    rw [hPS,map_smul,hSP,smul_smul,← pow_two,inv_pow]
    simp [a]
  let T := {w : ℂ // w ∈ rightHalfPlane (1 / 2)}
  let U (w : T) := Q w.val - S
  let V (w : T) := S.comp ((normalSourceReducedMiddle F s w.val).comp S)
  have hEq : EqOn U V {w : T | w.val.im ≠ 0} := by
    intro w hw
    let β := w.val * (1 - w.val)
    have hIm : β.im ≠ 0 := fun he => hw ((right_spectral_parameter_real_iff _ w.property).mp he)
    have hPole : β ≠ (v : ℂ) := fun he => hIm (by rw [he,Complex.ofReal_im])
    have hRβ := actual_laplacian_has_nonreal_resolvent (sourceGroup s) (F.graph s) β hIm
    let R := partialResolvent A β
    have hLeft : ∀ x : A.domain, S (A x - (-1 : ℂ) • (x : H)) = (x : H) :=
      fun x => by simpa only [neg_smul,one_smul,sub_neg_eq_add] using hSl x
    have hRight (y : H) : ∃ hy : S y ∈ A.domain, A ⟨S y,hy⟩ - (-1 : ℂ) • S y = y := by
      obtain ⟨hy,he⟩ := hSr y
      exact ⟨hy,by simpa only [neg_smul,one_smul,sub_neg_eq_add] using he⟩
    have hF := reduced_resolvent_fixed_inverse_sandwich A β (-1) (v : ℂ) R S (Q w.val) P
      (sub_ne_zero.mp (by simpa only [sub_neg_eq_add] using ha)) hPole
      (partialResolvent_left A β hRβ) hLeft (partialResolvent_right A β hRβ) hRight
      (hQP w.val w.property hPole).2 hSPS
    simpa only [U,V,normalSourceReducedMiddle,sub_neg_eq_add,β,P,Q,v] using hF
  have hQcont : Continuous (fun w : T => Q w.val) :=
    continuousOn_iff_continuous_domRestrict.mp hQ.continuousOn
  have hU : Continuous U := hQcont.sub continuous_const
  let δ (w : T) := w.val * (1 - w.val) + 1
  have hδ : Continuous δ := by unfold δ; fun_prop
  have hM : Continuous (fun w : T => normalSourceReducedMiddle F s w.val) :=
    ((hδ.smul continuous_const).add ((hδ.pow 2).smul hQcont)).sub
      ((continuous_const.add hδ).smul continuous_const)
  have hV : Continuous V := by
    change Continuous (fun w : T => S * (normalSourceReducedMiddle F s w.val * S))
    exact continuous_const.mul (hM.mul continuous_const)
  exact hEq.closure hU hV (rightSpectralParameter_nonreal_dense (⟨z,hz⟩ : T))

end WP.V5.Spectral.SchulzeExact
