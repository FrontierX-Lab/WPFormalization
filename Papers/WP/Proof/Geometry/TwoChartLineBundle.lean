import Mathlib.Topology.VectorBundle.Basic
import Mathlib.Tactic

noncomputable section
namespace WP.Geometry.ComplexClutching
open Set Topology Bundle

variable {B : Type*}

def coordScalar (c : B → ℂ) (i j : Bool) (b : B) : ℂ :=
  if i=j then 1 else if i=false then (c b)⁻¹ else c b

theorem coordScalar_self (c : B → ℂ) (i : Bool) (b : B) : coordScalar c i i b=1 := by
  simp [coordScalar]

theorem coordScalar_comp (U : Bool → Set B) (c : B → ℂ)
    (hn : ∀ b∈U false ∩ U true,c b≠0) (i j k : Bool) (b : B)
    (hb : b∈U i ∩ U j ∩ U k) : coordScalar c j k b * coordScalar c i j b = coordScalar c i k b := by
  cases i <;> cases j <;> cases k <;> simp only [coordScalar,ite_true,Bool.false_eq_true,
    Bool.true_eq_false,ite_false,one_mul,mul_one]
  all_goals
    have hcn : c b≠0 := hn b (by simp only [mem_inter_iff] at hb ⊢; tauto)
    field_simp

variable [TopologicalSpace B]

theorem coordScalar_continuousOn (U : Bool → Set B) (c : B → ℂ)
    (hc : ContinuousOn c (U false ∩ U true)) (hn : ∀ b∈U false ∩ U true,c b≠0)
    (i j : Bool) : ContinuousOn (coordScalar c i j) (U i ∩ U j) := by
  cases i <;> cases j
  · change ContinuousOn (fun _ : B => (1:ℂ)) _
    exact continuousOn_const
  · change ContinuousOn (fun b => (c b)⁻¹) _
    exact hc.inv₀ hn
  · change ContinuousOn c (U true ∩ U false)
    simpa only [inter_comm] using hc
  · change ContinuousOn (fun _ : B => (1:ℂ)) _
    exact continuousOn_const

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Actual continuous complex vector bundle constructed from genuine scalar two-chart transition data.
The source data supply functions on an open cover, not a bundle or a classification conclusion. -/
def twoChartScalarCore (U : Bool → Set B) (hU : ∀ i,IsOpen (U i))
    (hcover : ∀ b,∃ i,b∈U i) (c : B → ℂ)
    (hc : ContinuousOn c (U false ∩ U true)) (hn : ∀ b∈U false ∩ U true,c b≠0) :
    VectorBundleCore ℂ B F Bool where
  baseSet := U
  isOpen_baseSet := hU
  indexAt b := Classical.choose (hcover b)
  mem_baseSet_at b := Classical.choose_spec (hcover b)
  coordChange i j b := coordScalar c i j b • ContinuousLinearMap.id ℂ F
  coordChange_self i b _ v := by simp [coordScalar_self]
  continuousOn_coordChange i j := (coordScalar_continuousOn U c hc hn i j).smul continuousOn_const
  coordChange_comp i j k b hb v := by
    simp only [smul_apply,ContinuousLinearMap.id_apply,smul_smul]
    rw [coordScalar_comp U c hn i j k b hb]

theorem twoChartScalarCore_transition (U : Bool → Set B) (hU : ∀ i,IsOpen (U i))
    (hcover : ∀ b,∃ i,b∈U i) (c : B → ℂ)
    (hc : ContinuousOn c (U false ∩ U true)) (hn : ∀ b∈U false ∩ U true,c b≠0)
    (b : B) (v : F) : (twoChartScalarCore U hU hcover c hc hn).coordChange false true b v = (c b)⁻¹ • v := by
  simp [twoChartScalarCore,coordScalar]

end WP.Geometry.ComplexClutching
