import Mathlib

noncomputable section
namespace WP.HigherOrder.V5
open Set Filter
open scoped Topology

/-- Ordinary joint analytic charts with proved overlap equality glue without
introducing a new coefficient or remainder hypothesis. -/
lemma gaussian_analytic_product_glue {ι : Type*} (s : ι → Set ℂ) (r : ℝ)
    (f : ι → ℂ × ℂ → ℂ) (hs : ∀ i, IsOpen (s i))
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) (s i ×ˢ Metric.ball 0 r))
    (hagree : ∀ i j Y, Y ∈ s i → Y ∈ s j → ∀ u ∈ Metric.ball (0:ℂ) r,
      f i (Y,u) = f j (Y,u)) :
    ∃ F : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ F ((⋃ i, s i) ×ˢ Metric.ball 0 r) ∧
      ∀ i Y, Y ∈ s i → ∀ u ∈ Metric.ball (0:ℂ) r, F (Y,u) = f i (Y,u) := by
  classical
  let F : ℂ × ℂ → ℂ := fun v =>
    if h : v.1 ∈ ⋃ i, s i then f (Classical.choose (mem_iUnion.mp h)) v else 0
  have heq (i : ι) (Y : ℂ) (hY : Y ∈ s i) (u : ℂ) (hu : u ∈ Metric.ball (0:ℂ) r) :
      F (Y,u) = f i (Y,u) := by
    have hmem : Y ∈ ⋃ i, s i := mem_iUnion.mpr ⟨i,hY⟩
    dsimp only [F]
    rw [dite_eq_left hmem]
    exact hagree _ i Y (Classical.choose_spec (mem_iUnion.mp hmem)) hY u hu
  refine ⟨F,?_,heq⟩
  intro v hv
  obtain ⟨i,hi⟩ := mem_iUnion.mp hv.1
  apply (hf i v ⟨hi,hv.2⟩).congr
  filter_upwards [((hs i).prod Metric.isOpen_ball).mem_nhds ⟨hi,hv.2⟩] with w hw
  exact (heq i w.1 hw.1 w.2 hw.2).symm

lemma gaussian_convex_segment_neighborhood (a b : ℝ) (U : Set ℂ) (hU : IsOpen U)
    (hcover : ∀ Y ∈ Icc a b, (Y:ℂ) ∈ U) :
    ∃ V : Set ℂ, IsOpen V ∧ Convex ℝ V ∧ (∀ Y ∈ Icc a b, (Y:ℂ) ∈ V) ∧ V ⊆ U := by
  let S : Set ℂ := Complex.ofReal '' Icc a b
  have hSc : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hSv : Convex ℝ S := by
    rintro z ⟨x,hx,rfl⟩ w ⟨y,hy,rfl⟩ c d hc hd hcd
    refine ⟨c*x+d*y,(convex_Icc (𝕜:=ℝ) a b) hx hy hc hd hcd,?_⟩
    simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.real_smul]
  have hSU : S ⊆ U := by rintro z ⟨Y,hY,rfl⟩;exact hcover Y hY
  obtain ⟨ε,hε,hεU⟩ := hSc.exists_thickening_subset_open hU hSU
  refine ⟨Metric.thickening ε S,Metric.isOpen_thickening,hSv.thickening ε,?_,hεU⟩
  intro Y hY
  exact Metric.self_subset_thickening hε S ⟨Y,hY,rfl⟩

end WP.HigherOrder.V5
