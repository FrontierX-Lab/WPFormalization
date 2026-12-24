import Papers.WP.Proof.Spectral.RawLowSpace.RawSpace
import Papers.WP.Proof.Spectral.RawLowSpace.LiteralUnit

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.RawLowSpace
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.CriticalMatching
open WP.V5.Spectral.ActualLowFamily WP.V5.Spectral.ActualConjugation
open WP.V5.Spectral.ActualSmoothL2 WP.V5.Spectral.OriginalRayleigh
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
variable (Γ:Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

def augmentedVector (t:ℝ) : Option (ModeIndex Γ hG t)→(ActualOperator.laplacian Γ hG).domain :=
  fun i=>i.elim (normalizedLiteralConstant Γ hG) (domainVector Γ hG t)

def augmentedEnergy (t:ℝ) : Option (ModeIndex Γ hG t)→ℝ :=
  fun i=>i.elim 0 (modeEnergy Γ hG t)

lemma augmentedVector_orthonormal (t:ℝ) :
    Orthonormal ℂ (fun i=>(augmentedVector Γ hG t i:ActualPDE.L2Space Γ)) := by
  constructor
  · intro i
    cases i with
    | none=>exact normalizedLiteralConstant_norm Γ hG
    | some i=>exact (modeVector_orthonormal Γ hG t).1 i
  · intro i j hij
    have hmem (i:ModeIndex Γ hG t) : modeVector Γ hG t i∈actualWindowSpace Γ hG t:=
      (eigenspace_le_actualWindowSpace Γ hG t i.1.val (modeEnergy_positive_le Γ hG t i).1
        (modeEnergy_positive_le Γ hG t i).2) (modeVector_mem Γ hG t i)
    cases i with
    | none=>
      cases j with
      | none=>exact False.elim (hij rfl)
      | some j=>exact normalizedLiteralConstant_orthogonal Γ hG t _ (hmem j)
    | some i=>
      cases j with
      | none=>exact inner_eq_zero_symm.mpr (normalizedLiteralConstant_orthogonal Γ hG t _ (hmem i))
      | some j=>exact (modeVector_orthonormal Γ hG t).2 (fun h=>hij (congrArg some h))

lemma augmentedVector_eigen (t:ℝ) (i:Option (ModeIndex Γ hG t)) :
    (ActualOperator.laplacian Γ hG) (augmentedVector Γ hG t i)=
      (augmentedEnergy Γ hG t i:ℂ) • (augmentedVector Γ hG t i:ActualPDE.L2Space Γ) := by
  cases i with
  | none=>simpa only [augmentedVector,augmentedEnergy,Option.elim_none,Complex.ofReal_zero,zero_smul]
      using normalizedLiteralConstant_eigen Γ hG
  | some i=>exact domainVector_eigen Γ hG t i

/-- The constructed eigenfamily spans exactly the full actual positive
prefix PLUS the literal constant, including its actual value graph. -/
lemma augmentedVector_span (t:ℝ) :
    Submodule.span ℂ (Set.range (fun i=>(augmentedVector Γ hG t i:ActualPDE.L2Space Γ)))=
      windowPlusConstant Γ hG t := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    cases i with
    | none=>
      apply Submodule.mem_sup_right
      rw [←normalizedLiteralConstant_span Γ hG]
      exact Submodule.subset_span (Set.mem_singleton _)
    | some i=>
      apply Submodule.mem_sup_left
      exact (eigenspace_le_actualWindowSpace Γ hG t i.1.val (modeEnergy_positive_le Γ hG t i).1
        (modeEnergy_positive_le Γ hG t i).2) (modeVector_mem Γ hG t i)
  · apply sup_le
    · rw [←original_mode_span_eq_window Γ hG t]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨some i,rfl⟩
    · rw [←normalizedLiteralConstant_span Γ hG]
      apply Submodule.span_le.mpr
      rintro _ hx
      rcases Set.mem_singleton_iff.mp hx with rfl
      exact Submodule.subset_span ⟨none,rfl⟩

/-- Original Rayleigh for EVERY vector of the complete actual low space
plus literal constant. Its bound is produced, not a paper-result field. -/
theorem windowPlusConstant_rayleigh (t:ℝ) (ht:0 ≤ t) (u:ActualPDE.L2Space Γ)
    (hu:u∈windowPlusConstant Γ hG t) :
    WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG u≤
      ENNReal.ofReal t*ENNReal.ofReal (‖u‖^2) := by
  classical
  rw [←augmentedVector_span Γ hG t] at hu
  obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
  have he:=source_finite_eigenfamily_rayleigh Γ hG (augmentedVector Γ hG t)
    (augmentedEnergy Γ hG t) (augmentedVector_eigen Γ hG t) (augmentedVector_orthonormal Γ hG t)
    t (fun i=>by cases i with
      | none=>exact ht
      | some i=>exact (modeEnergy_positive_le Γ hG t i).2) c
  rw [hc] at he
  exact he

/-- The SAME original raw representative carries the proved bound. -/
theorem rawWindow_rayleigh (t:ℝ) (ht:0 ≤ t) (f:rawWindow Γ hG t) :
    WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG ((rawWindow_smooth Γ hG t f).2.toLp f.val)≤
      ENNReal.ofReal t*ENNReal.ofReal (‖(rawWindow_smooth Γ hG t f).2.toLp f.val‖^2) :=
  windowPlusConstant_rayleigh Γ hG t ht _ (rawToWindow Γ hG t f).property
end WP.V5.Spectral.RawLowSpace
