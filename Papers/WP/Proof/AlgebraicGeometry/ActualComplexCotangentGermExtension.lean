import Papers.WP.Proof.AlgebraicGeometry.ActualComplexCotangentAverage

/-! A smooth extension on one compact support from germs along the zero locus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision

open WP.External.TopPairing Pieces


variable {g n d N : ℕ} {ι : Type} {Y : ι → Family g n} {P : Pieces Y d}
    (R : P.Pairs) (p : Fin n) (u : Cutoff P) (i : Index Y)


theorem extend_on_support (a b : Model d → ℂ)
    (ha : ContinuousOn a (P u.target).coordinates.domain)
    (hb : ∀ x ∈ u.support, a x = 0 → ∃ W ∈ 𝓝 x, ∃ f : Model d → ℂ,
      ContDiffOn ℝ ∞ f W ∧ ∀ y ∈ W, a y = 0 → f y = b y) :
    ∃ f : Model d → ℂ, ContDiff ℝ ∞ f ∧ ∀ x ∈ u.support, a x = 0 → f x = b x := by
  let t : Model d → Set ℂ := fun y => {z | y ∈ u.support → a y = 0 → z = b y}
  have ht (x : Model d) : Convex ℝ (t x) := by
    intro v hv w hw r s _ _ hrs h h'
    rw [hv h h',hw h h',← add_smul,hrs,one_smul]
  have hloc (x : Model d) : ∃ W ∈ 𝓝 x, ∃ f : Model d → ℂ,
      ContDiffOn ℝ ∞ f W ∧ ∀ y ∈ W, f y ∈ t y := by
    by_cases h : x ∈ u.support
    · by_cases h' : a x = 0
      · obtain ⟨W,hw,f,hf,he⟩ := hb x h h'
        exact ⟨W,hw,f,hf,fun y hy _ => he y hy⟩
      have hc := ha.continuousAt ((P u.target).coordinates.isOpen.mem_nhds (u.inside h))
      exact ⟨{y | a y ≠ 0},hc.eventually_ne h',fun _ => 0,contDiffOn_const,
        fun _ hn _ hz => (hn hz).elim⟩
    exact ⟨u.supportᶜ,u.compact.isClosed.isOpen_compl.mem_nhds h,fun _ => 0,
      contDiffOn_const,fun _ hn h₁ _ => (hn h₁).elim⟩
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (modelWithCornersSelf ℝ (Model d)) (n := ⊤) ht (by
      intro x
      obtain ⟨W,hw,f,hf,he⟩ := hloc x
      exact ⟨W,hw,f,contMDiffOn_iff_contDiffOn.mpr hf,he⟩)
  exact ⟨g,contMDiff_iff_contDiff.mp g.contMDiff,hg⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
