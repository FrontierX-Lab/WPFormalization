import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.CuspMeridianMonodromy
import Papers.WP.Proof.Geometry.FiniteDeepCuspBoundary

/-! A deck class with representatives outside every compact set of an
actual marked quotient pulls back to the cyclic class of a cofinite cusp. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Local.BorderedWP.TraceCoordinates

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily

/-- The target loop escapes on the actual quotient. Moving its upstairs
path through the same geometric marking locates its entire source image in
one original cusp, and hence records the corresponding signed deck power. -/
theorem marked_escaping_deck_has_source_cusp_power
    (Γ Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hArea : OrbitSurface.area Γ univ ≠ ⊤) (F : ℍ ≃ₜ ℍ)
    (H : OrbitSurface Γ ≃ₜ OrbitSurface Δ)
    (hH : ∀ z, OrbitSurface.projection Δ (F z) = H (OrbitSurface.projection Γ z))
    (a : Γ) (d : Δ) (hF : ∀ z, F (a • z) = d • F z)
    (hEsc : ∀ K : Set (OrbitSurface Δ), IsCompact K →
      ∃ (x : ℍ) (p : Path x (d • x)), ∀ t, OrbitSurface.projection Δ (p t) ∉ K) :
    ∃ (c : ParabolicCuspClass Γ) (b : Γ) (n : ℤ),
      a = b * (cuspClassPrimitive Γ c).val ^ n * b⁻¹ := by
  let U := cuspClassRegionAt Γ fillCut
  let K := deepParabolicTruncation Γ fillCut
  have hK : IsCompact K := isCompact_deepParabolicTruncation Γ hArea fillCut fillCut_pos
  obtain ⟨x, p, hp⟩ := hEsc (H '' K) (hK.image H.continuous)
  have hLast : F.symm (d • x) = a • F.symm x := by
    apply F.injective
    rw [F.apply_symm_apply, hF, F.apply_symm_apply]
  let y := F.symm x
  let q : Path y (a • y) := (p.map F.symm.continuous).cast rfl hLast.symm
  let l := Loops.projectedLoop Γ a q
  have hOutside (t : unitInterval) : l t ∉ K := by
    intro ht
    have he : OrbitSurface.projection Δ (p t) = H (l t) := by
      change OrbitSurface.projection Δ (p t) = H (OrbitSurface.projection Γ (F.symm (p t)))
      rw [← hH, F.apply_symm_apply]
    apply hp t
    rw [he]
    exact mem_image_of_mem H ht
  have hUnion : range l ⊆ ⋃ c, U c := by
    rintro _ ⟨t, rfl⟩
    have h := hOutside t
    change l t ∉ (parabolicThinPart Γ fillCut)ᶜ at h
    rwa [mem_compl_iff, not_not, parabolicThinPart_eq_cuspClassRegions] at h
  obtain ⟨c, hc⟩ := mem_iUnion.mp (hUnion (mem_range_self (0 : unitInterval)))
  let V := ⋃ j : {j : ParabolicCuspClass Γ // j ≠ c}, U j.val
  have hDis : Disjoint (U c) V := by
    rw [disjoint_iUnion_right]
    intro j
    have he := cuspClassClosedTails_pairwiseDisjoint Γ fillCut fillCut_pos
      (by norm_num [fillCut]) (Ne.symm j.property)
    exact he.mono subset_closure subset_closure
  have hPart : range l ⊆ U c ∪ V := by
    intro z hz
    obtain ⟨d, hd⟩ := mem_iUnion.mp (hUnion hz)
    by_cases h : d = c
    · exact Or.inl (h ▸ hd)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨d, h⟩, hd⟩)
  have hConn : IsPreconnected (range l) := isPreconnected_range l.continuous
  have hC : range l ⊆ U c := hConn.subset_left_of_subset_union
    (isOpen_cuspClassRegionAt Γ fillCut c)
    (isOpen_iUnion (fun j : {j : ParabolicCuspClass Γ // j ≠ c} =>
      isOpen_cuspClassRegionAt Γ fillCut j.val))
    hDis hPart ⟨l 0, mem_range_self _, hc⟩
  let e : OrbitSurface.projection Γ ⁻¹' {OrbitSurface.projection Γ y} := ⟨y, rfl⟩
  obtain ⟨b, n, hMono⟩ := original_full_cusp_chart_loop_monodromy Γ c e
    (Path.refl _) l (fun t => hC (mem_range_self t))
  have hClass : FundamentalGroup.fromPath
      ⟦(Path.refl _).trans (l.trans (Path.refl _).symm)⟧ = Loops.projectedLoopClass Γ a q := by
    change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk l
    simp only [Path.refl_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans]
  rw [hClass] at hMono
  change ((Loops.fundamentalGroupEquiv Γ y) (Loops.projectedLoopClass Γ a q)).unop = _ at hMono
  rw [Loops.fundamentalGroupEquiv_projectedLoop] at hMono
  exact ⟨c, b, n, hMono⟩

end WP.V5.Local.BorderedWP.TraceCoordinates
