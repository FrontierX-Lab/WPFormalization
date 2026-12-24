import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCyclePhysicalApprox

/-! Pointwise error bounds. Smooth approximation for any local regularity test admitting bumps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
open Physical.Surgery


theorem variable_approximation {Y : Type} [TopologicalSpace Y] [SecondCountableTopology Y]
    {U : Set Y} (f : Y → ℂ) (P : (Y → ℝ) → Prop) (δ : Y → ℝ)
    (hb : ∀ x ∈ U, ∃ b : Y → ℝ, P b ∧ 1 < b x ∧
      ∀ y ∈ U, ContinuousAt b y ∧ 0 ≤ b y ∧ (b y ≠ 0 → ‖f x - f y‖ ≤ δ y)) :
    ∃ g : Y → ℂ, ∀ y ∈ U, ContinuousAt g y ∧ ‖g y - f y‖ ≤ δ y ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : E → Y) (a : E),
        u a = y → (∀ b, P b → ContDiffAt ℝ 1 (b ∘ u) a) → ContDiffAt ℝ 1 (g ∘ u) a := by
  choose b hp h₀ h using hb
  have hU : IsLindelof U := .of_coe
  have h₁ (x) (hx : x ∈ U) : {y | 1 < b x hx y} ∈ 𝓝 x :=
    (h x hx x hx).1 (lt_mem_nhds (h₀ x hx))
  obtain ⟨S,hS,hs⟩ := hU.elim_nhds_subcover' _ h₁
  let _ := hS.toEncodable
  let e : S ↪ ℕ := ⟨_,Encodable.encode_injective⟩
  let w : Y → S → ℝ := fun y i => b i.val.val i.val.property y
  let c : S → ℂ := fun i => f i.val.val
  refine ⟨fun y => mixture e (w y) c,?_⟩
  intro y hy
  obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp (hs hy)
  have hj : 1 < w y ⟨x,hx⟩ := hxy
  have hw (i : S) := h i.val.val i.val.property y hy
  refine ⟨mixture_continuous e w c (fun i => (hw i).1) hj,
    mixture_dist e _ c hj.le (fun i => (hw i).2.1) (fun i => (hw i).2.2),?_⟩
  intro E _ _ u a he h'
  exact mixture_regular e (w ∘ u) c (fun i => h' _ (hp i.val.val i.val.property))
    (j := ⟨x,hx⟩) (by rw [Function.comp_apply,he]; exact hj)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
