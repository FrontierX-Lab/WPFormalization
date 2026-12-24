import Papers.WP.Proof.Geometry.ActualShortCorePacking
import Papers.WP.Proof.Geometry.ActualThinClassification
import Papers.WP.Proof.Geometry.HyperbolicThickFiniteNet

noncomputable section
open scoped MatrixGroups UpperHalfPlane Topology ENNReal
open Set MeasureTheory
open WP.External.HyperbolicPacking

namespace WP.Geometry.HyperbolicModel.ActualSurface
open PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hf : OrbitSurface.area Γ univ ≠ ⊤)
include hf

/-- Every bounded-length collection of actual unoriented primitive classes
is finite on the same complete finite-area quotient. The proof combines
actual disjoint collar area for the short cores with the proved compact
thick set and the actual primitive-axis thin/thick dichotomy. -/
theorem finite_short_classes_of_finite_area (L : ℝ) :
    Set.Finite {c : Classes.Primitive Γ | Classes.length Γ c ≤ L} := by
  apply ((HyperbolicCollar.shortCoreClasses_finite Γ hf).union
    (finite_short_classes_meeting_thick Γ hf L)).subset
  intro c hc
  rcases class_short_or_meets_thick Γ hf c with hs | ht
  · exact Or.inl hs
  · exact Or.inr ⟨hc,ht⟩

/-- The actual full short spectrum, defined after its finiteness has been
proved; neither a short-list interface nor ambient compactness is assumed. -/
def shortClassesOfFiniteArea (L : ℝ) : Finset (Classes.Primitive Γ) :=
  (finite_short_classes_of_finite_area Γ hf L).toFinset

@[simp] theorem mem_shortClassesOfFiniteArea (L : ℝ) (c : Classes.Primitive Γ) :
    c ∈ shortClassesOfFiniteArea Γ hf L ↔ (Classes.representative Γ c).period ≤ L :=
  Set.Finite.mem_toFinset _

theorem shortClassesOfFiniteArea_nonpositive (L : ℝ) (hL : L ≤ 0) :
    shortClassesOfFiniteArea Γ hf L = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  have h := (mem_shortClassesOfFiniteArea Γ hf L c).mp hc
  exact (not_lt_of_ge (h.trans hL)) (Classes.representative Γ c).period_pos

theorem shortClassesOfFiniteArea_mono {L M : ℝ} (hLM : L ≤ M) :
    shortClassesOfFiniteArea Γ hf L ⊆ shortClassesOfFiniteArea Γ hf M := by
  intro c hc
  exact (mem_shortClassesOfFiniteArea Γ hf M c).mpr
    (((mem_shortClassesOfFiniteArea Γ hf L c).mp hc).trans hLM)

end WP.Geometry.HyperbolicModel.ActualSurface
