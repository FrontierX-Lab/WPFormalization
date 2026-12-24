import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeHeight

/-! Local conditions on the compact central supports extend to all nearby fibre supports. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

namespace FibreIntegral.Relative.Nearby

open Set

variable {E : Type} [NormedAddCommGroup E] {x : E}
    {w : E × ℂ → ℝ}

theorem on_support {P : E × ℂ → Prop} (hw : HasCompactSupport w)
    (h : ∀ z, (x, z) ∈ tsupport w → ∀ᶠ p in 𝓝 (x, z), P p) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ tsupport (restrict y w), P (y, z) := by
  let K := tsupport w ∩ (interior {p | P p})ᶜ
  have hc : IsCompact K := IsCompact.inter_right hw isOpen_interior.isClosed_compl
  have hn : x ∉ Prod.fst '' K := by
    rintro ⟨⟨a, z⟩,⟨h₁,h₂⟩,rfl⟩
    exact h₂ (mem_interior_iff_mem_nhds.mpr (h z h₁))
  filter_upwards [(hc.image continuous_fst).isClosed.isOpen_compl.mem_nhds hn] with y hy z hz
  have ht : (y, z) ∈ tsupport w := by
    by_contra hu
    apply (notMem_tsupport_iff_eventuallyEq.mpr _ : z ∉ tsupport (restrict y w)) hz
    exact (notMem_tsupport_iff_eventuallyEq.mp hu).comp_tendsto
      ((continuous_const.prodMk continuous_id).tendsto z)
  apply interior_subset (s := {p | P p})
  by_contra h'
  exact hy ⟨_,⟨ht,h'⟩,rfl⟩

theorem tsupport_restrict {y : E} {z : ℂ} (hz : z ∈ tsupport (restrict y w)) :
    (y, z) ∈ tsupport w := by
  by_contra hu
  apply (notMem_tsupport_iff_eventuallyEq.mpr _ : z ∉ tsupport (restrict y w)) hz
  exact (notMem_tsupport_iff_eventuallyEq.mp hu).comp_tendsto
    ((continuous_const.prodMk continuous_id).tendsto z)

theorem on_overlap {P : E × ℂ → Prop} {v : E × ℂ → ℝ} (hw : HasCompactSupport w)
    (h : ∀ z, (x, z) ∈ tsupport w → (x, z) ∈ tsupport v → ∀ᶠ p in 𝓝 (x, z), P p) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ tsupport (restrict y w),
      z ∈ tsupport (restrict y v) → P (y, z) := by
  have hm : ∀ z, (x, z) ∈ tsupport w →
      ∀ᶠ p in 𝓝 (x, z), p ∈ tsupport v → P p := by
    intro z hz
    by_cases hv : (x, z) ∈ tsupport v
    · exact (h z hz hv).mono fun _ h' _ => h'
    filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hv] with y hy
    exact fun h' => (hy h').elim
  filter_upwards [on_support hw hm] with y hy z hz hv
  exact hy _ hz (tsupport_restrict hv)

theorem restrict_compact (y : E) (hc : HasCompactSupport w) :
    HasCompactSupport (restrict y w) := by
  apply HasCompactSupport.of_support_subset_isCompact (IsCompact.image hc continuous_snd)
  intro z hz
  exact ⟨(y, z),subset_closure hz,rfl⟩

end FibreIntegral.Relative.Nearby

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
