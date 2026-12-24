import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteContourCosts
import Mathlib.Tactic.DeriveCountable

/-! A finite original contour chain has a countable shape and finitely
many compactly varying intermediate contour times. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped Topology ENNReal

namespace WP.V5.Brownian.TangentCoding

inductive FiniteContourChainShape where
  | point
  | tree
  | label
  | concat : FiniteContourChainShape → FiniteContourChainShape → FiniteContourChainShape
  | reverse : FiniteContourChainShape → FiniteContourChainShape
  deriving Countable

abbrev ContourTime (T : ℝ) := Icc (0 : ℝ) T

def FiniteContourChainWitness (T : ℝ) : FiniteContourChainShape → Type
  | .point | .tree | .label => Unit
  | .concat l r => ContourTime T × FiniteContourChainWitness T l × FiniteContourChainWitness T r
  | .reverse l => FiniteContourChainWitness T l

instance finiteContourChainWitnessTopology (T : ℝ) (q : FiniteContourChainShape) :
    TopologicalSpace (FiniteContourChainWitness T q) := by
  induction q with
  | point | tree | label => exact (inferInstance : TopologicalSpace Unit)
  | concat l r hL hR =>
    change TopologicalSpace (ContourTime T × FiniteContourChainWitness T l × FiniteContourChainWitness T r)
    let _ := hL
    let _ := hR
    infer_instance
  | reverse l hL => exact hL

instance (T : ℝ) (q : FiniteContourChainShape) : CompactSpace (FiniteContourChainWitness T q) := by
  induction q with
  | point | tree | label => exact (inferInstance : CompactSpace Unit)
  | concat l r hL hR =>
    change CompactSpace (ContourTime T × FiniteContourChainWitness T l × FiniteContourChainWitness T r)
    let _ := hL
    let _ := hR
    infer_instance
  | reverse l hL => exact hL

def finiteContourChainValid (T : ℝ) (e : C(ℝ,ℝ)) :
    (q : FiniteContourChainShape) → ContourTime T → ContourTime T → FiniteContourChainWitness T q → Prop
  | .point, s, t, _ => s = t
  | .tree, s, t, _ => finiteTreeSame T e s t
  | .label, _, _, _ => True
  | .concat l r, s, t, w =>
    finiteContourChainValid T e l s w.1 w.2.1 ∧ finiteContourChainValid T e r w.1 t w.2.2
  | .reverse l, s, t, w => finiteContourChainValid T e l t s w

def finiteContourChainWeight (T : ℝ) (z : C(ℝ,ℝ)) :
    (q : FiniteContourChainShape) → ContourTime T → ContourTime T → FiniteContourChainWitness T q → ℝ
  | .point, _, _, _ | .tree, _, _, _ => 0
  | .label, s, t, _ => circleLabelCost T z s t
  | .concat l r, s, t, w =>
    finiteContourChainWeight T z l s w.1 w.2.1 + finiteContourChainWeight T z r w.1 t w.2.2
  | .reverse l, s, t, w => finiteContourChainWeight T z l t s w

theorem finiteContourChainWeight_nonneg (T : ℝ) (z : C(ℝ,ℝ)) (q : FiniteContourChainShape)
    (s t : ContourTime T) (w : FiniteContourChainWitness T q) :
    0 ≤ finiteContourChainWeight T z q s t w := by
  induction q generalizing s t with
  | point | tree => exact le_rfl
  | label => exact circleLabelCost_nonneg T z z.continuous s t
  | concat _ _ hl hr => exact add_nonneg (hl s w.1 w.2.1) (hr w.1 t w.2.2)
  | reverse _ hi => exact hi t s w

theorem finiteContourChain_of_valid (T : ℝ) (e z : C(ℝ,ℝ)) (q : FiniteContourChainShape)
    (s t : ContourTime T) (w : FiniteContourChainWitness T q)
    (hw : finiteContourChainValid T e q s t w) :
    CodeChain (finiteTreeSame T e) (finiteCost T z) s t
      (ENNReal.ofReal (finiteContourChainWeight T z q s t w)) := by
  induction q generalizing s t with
  | point =>
    change s = t at hw
    subst t
    simpa only [finiteContourChainWeight, ENNReal.ofReal_zero] using
      (CodeChain.nil s : CodeChain (finiteTreeSame T e) (finiteCost T z) s s 0)
  | tree =>
    simpa only [finiteContourChainWeight, ENNReal.ofReal_zero] using
      (CodeChain.sameTreePoint hw : CodeChain (finiteTreeSame T e) (finiteCost T z) s t 0)
  | label => exact CodeChain.labelLeg s t
  | concat l r hl hr =>
    obtain ⟨h₁,h₂⟩ := hw
    rw [finiteContourChainWeight, ENNReal.ofReal_add
      (finiteContourChainWeight_nonneg T z l s w.1 w.2.1)
      (finiteContourChainWeight_nonneg T z r w.1 t w.2.2)]
    exact CodeChain.concat (hl s w.1 w.2.1 h₁) (hr w.1 t w.2.2 h₂)
  | reverse _ hi => exact CodeChain.reverse (hi t s w hw)

theorem valid_of_finiteContourChain (T : ℝ) (e z : C(ℝ,ℝ))
    {s t : ContourTime T} {d : ℝ≥0∞} (h : CodeChain (finiteTreeSame T e) (finiteCost T z) s t d) :
    ∃ (q : FiniteContourChainShape) (w : FiniteContourChainWitness T q),
      finiteContourChainValid T e q s t w ∧ d = ENNReal.ofReal (finiteContourChainWeight T z q s t w) := by
  induction h with
  | nil x => exact ⟨.point,(),rfl,ENNReal.ofReal_zero.symm⟩
  | sameTreePoint h => exact ⟨.tree,(),h,ENNReal.ofReal_zero.symm⟩
  | labelLeg x y => exact ⟨.label,(),trivial,rfl⟩
  | @concat x y t d₁ d₂ _ _ h₁ h₂ =>
    obtain ⟨l,u,hL,hU⟩ := h₁
    obtain ⟨r,v,hR,hV⟩ := h₂
    refine ⟨.concat l r,(y,u,v),⟨hL,hR⟩,?_⟩
    change d₁ + d₂ = ENNReal.ofReal
      (finiteContourChainWeight T z l x y u + finiteContourChainWeight T z r y t v)
    rw [hU,hV,ENNReal.ofReal_add
      (finiteContourChainWeight_nonneg T z l x y u) (finiteContourChainWeight_nonneg T z r y t v)]
  | reverse _ h =>
    obtain ⟨q,w,hw,h⟩ := h
    exact ⟨.reverse q,w,hw,h⟩

end WP.V5.Brownian.TangentCoding
