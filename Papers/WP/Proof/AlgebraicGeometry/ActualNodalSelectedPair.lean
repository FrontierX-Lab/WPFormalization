import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNodeOpenSeparation

/-! An affine smoothing chart meeting exactly one prescribed singular point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice.Independent


theorem separation {X : Scheme.{0}} [IsReduced X] {g : ℕ}
    (q : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFinitePresentation q]
    (F : PrestableFieldFibre q g) (z : X) (hz : z ∉ q.smoothLocus) :
    ∃ U W : X.Opens, IsAffineOpen U ∧ IsAffineOpen W ∧ U ⊔ W = ⊤ ∧ z ∈ U ∧
      (∀ x ∈ U, x ∉ q.smoothLocus → x = z) ∧
      Smooth ((U ⊓ W : X.Opens).ι ≫ q) := by
  classical
  let _ := F.proper
  let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace q
  let _ : IsNoetherian X := ⟨⟩
  let J := irreducibleComponents X
  let _ : Finite J := (NoetherianSpace.finite_irreducibleComponents (α := X)).to_subtype
  let gen (i : J) := (genericPoints.ofComponent i).val
  let S := insert z (Set.range gen)
  let K := (q.smoothLocus : Set X)ᶜ \ {z}
  have hK : IsClosed K := by
    have hf : K.Finite := (actualNodalCurve_nonSmooth_finite q F.nodal).sdiff
    have ha : K = ⋃ i ∈ K, ({i} : Set X) := by ext; simp
    rw [ha]
    exact hf.isClosed_biUnion fun i hi => actualNodalCurve_nonSmooth_point_closed q F.nodal i hi.1
  let D : X.Opens := ⟨Kᶜ,hK.isOpen_compl⟩
  have hs : S ⊆ D := by
    rintro x (rfl | ⟨i,rfl⟩) hx
    · exact hx.2 rfl
    exact hx.1 (actualNodal_componentGenericPoint_mem_smoothLocus q F.nodal i.property
      (genericPoints.isGenericPoint_ofComponent i))
  obtain ⟨f,_,hf,hc,hn⟩ :=
    exists_actualNodalCurve_finiteProjectiveLineMap_smoothPoles q F
  let V := f ⁻¹ᵁ (linePolynomialChart ℂ true).opensRange
  have hv : S ⊆ V := by
    rintro x (rfl | ⟨i,rfl⟩)
    · have h : x ∈ V ⊔ q.smoothLocus := hc.symm ▸ Opens.mem_top x
      exact h.resolve_right hz
    obtain ⟨x,hx,_,_,hx',_⟩ := hn i i.2
    exact ((genericPoints.isGenericPoint_ofComponent i).specializes hx).mem_open V.isOpen hx'
  obtain ⟨U,hU,hsU,hUD⟩ := shrink V D
    ((isAffineOpen_opensRange (linePolynomialChart ℂ true)).preimage f)
    S ((Set.finite_range gen).insert z) hv hs
  have hzU := hsU (Set.mem_insert z _)
  have hu (x : X) (hx : x ∈ U) (hn : x ∉ q.smoothLocus) : x = z := by
    by_contra h
    exact hUD hx ⟨hn,h⟩
  have hg (Z) (hZ : Z ∈ irreducibleComponents X) : hZ.1.genericPoint ∈ U :=
    hsU (Set.mem_insert_of_mem _ (Set.mem_range_self (f := gen) ⟨Z,hZ⟩))
  obtain ⟨T,hT,ht⟩ := exists_actualNodalCurve_affineOpen_covering_complement q F U hg
  let L : X.Opens := ⟨({z} : Set X)ᶜ,
    (actualNodalCurve_nonSmooth_point_closed q F.nodal z hz).isOpen_compl⟩
  obtain ⟨W,hW,hw,hw'⟩ := shrink T L hT _
    (actualNodalCurve_outsideGenericOpen_finite q F.nodal U hg)
    (fun y hy => (show y ∈ T ⊔ U from ht.symm ▸ Opens.mem_top _).resolve_right hy)
    (fun y hy he => hy ((Set.mem_singleton_iff.mp he).symm ▸ hzU))
  refine ⟨U,W,hU,hW,?_,hzU,hu,?_⟩
  · apply top_unique
    intro y _
    by_cases hy : y ∈ U
    · exact Or.inl hy
    exact Or.inr (hw hy)
  have he : U ⊓ W ≤ q.smoothLocus := by
    intro x hx
    by_contra h
    exact hw' hx.2 (hu x hx.1 h)
  let _ := smoothLocus_openRestriction_smooth q
  rw [← X.homOfLE_ι he,Category.assoc]
  infer_instance

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice.Independent
