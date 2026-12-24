import Papers.WP.Proof.AlgebraicGeometry.ActualProjRegularCutAfterSaturation

/-! A single regular equation in the original saturated coordinate ring
can avoid the specified generic points of two closed subsets at once. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology

namespace WP.AlgebraicGeometry

universe w

variable {K A : Type*} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [IsNoetherianRing A] (𝒜 : ℕ → Submodule K A) [GradedRing 𝒜]

/-- An original homogeneous equation can be chosen regular in the actual
saturated coordinate ring while avoiding any finite family of original points. -/
theorem exists_actualProj_regularCut_after_saturation_avoids_finite
    {P : Type w} [Finite P] (point : P → Proj 𝒜) {d : ℕ}
    (hBase : ∀ x : Proj 𝒜, ∃ s : 𝒜 d, x ∈ Proj.basicOpen 𝒜 (s : A)) :
    ∃ s : 𝒜 d,
      IsRegular (Ideal.Quotient.mk (actualProjIrrelevantTorsionIdeal 𝒜).toIdeal (s : A)) ∧
      ∀ t, point t ∈ Proj.basicOpen 𝒜 (s : A) := by
  let I := actualProjIrrelevantTorsionIdeal 𝒜
  let G := actualProjSaturatedLinearGrade 𝒜
  let q := actualHomogeneousQuotientLinearMk 𝒜 I
  let e := actualProjSaturatedLinearIso 𝒜
  have hOpen (x : Proj G) (s : A) :
      x ∈ Proj.basicOpen G (q s) ↔ e.hom x ∈ Proj.basicOpen 𝒜 s := by
    have hPre : e.hom ⁻¹ᵁ Proj.basicOpen 𝒜 s = Proj.basicOpen G (q s) :=
      actualProjSaturatedLinearIso_preimage_basicOpen 𝒜 s
    change x ∈ Proj.basicOpen G (q s) ↔ x ∈ e.hom ⁻¹ᵁ Proj.basicOpen 𝒜 s
    rw [hPre]
  have hBaseG (x : Proj G) : ∃ f : G d, x ∈ Proj.basicOpen G (f : A ⧸ I.toIdeal) := by
    obtain ⟨s, hs⟩ := hBase (e.hom x)
    exact ⟨⟨q (s : A), q.2 s.property⟩, (hOpen x s).mpr hs⟩
  obtain ⟨f, hRegular, hAvoid⟩ := exists_actualProj_regular_section_of_irrelevantTorsionFree
    G (fun t => e.inv (point t)) d hBaseG (actualProjSaturatedLinear_noIrrelevantAnnihilator 𝒜)
  have hLift : ∃ s : A, s ∈ 𝒜 d ∧ q s = (f : A ⧸ I.toIdeal) := f.property
  obtain ⟨s, hs, hqs⟩ := hLift
  refine ⟨⟨s, hs⟩, ?_, ?_⟩
  · change IsRegular (q s)
    exact hqs.symm ▸ hRegular
  · intro t
    have ht : e.inv (point t) ∈ Proj.basicOpen G (q s) := by
      rw [hqs]
      exact hAvoid t
    have hPoint : e.hom (e.inv (point t)) = point t :=
      e.schemeIsoToHomeo.apply_symm_apply (point t)
    exact hPoint ▸ (hOpen (e.inv (point t)) s).mp ht

/-- The same regular homogeneous equation avoids all prescribed points and
lowers the dimensions of the ambient closed set and the closed bad set. -/
theorem exists_actualProj_regularCut_after_saturation_avoids_and_decreases_two
    [NoetherianSpace (Proj 𝒜)] {d m n : ℕ}
    {P : Type w} [Finite P] (point : P → Proj 𝒜)
    (hBase : ∀ x : Proj 𝒜, ∃ s : 𝒜 d, x ∈ Proj.basicOpen 𝒜 (s : A))
    {C D : Set (Proj 𝒜)} (hC : IsClosed C) (hD : IsClosed D)
    (hDimC : topologicalKrullDim C ≤ m) (hDimD : topologicalKrullDim D ≤ n) :
    ∃ s : 𝒜 d,
      IsRegular (Ideal.Quotient.mk (actualProjIrrelevantTorsionIdeal 𝒜).toIdeal (s : A)) ∧
      (∀ t, point t ∈ Proj.basicOpen 𝒜 (s : A)) ∧
      topologicalKrullDim {x : C | (x : Proj 𝒜) ∉ Proj.basicOpen 𝒜 (s : A)} < m ∧
      topologicalKrullDim {x : D | (x : Proj 𝒜) ∉ Proj.basicOpen 𝒜 (s : A)} < n := by
  let : QuasiSober C := hC.isClosedEmbedding_subtypeVal.quasiSober
  let : QuasiSober D := hD.isClosedEmbedding_subtypeVal.quasiSober
  let : Finite (irreducibleComponents C) :=
    Set.finite_coe_iff.mpr NoetherianSpace.finite_irreducibleComponents
  let : Finite (irreducibleComponents D) :=
    Set.finite_coe_iff.mpr NoetherianSpace.finite_irreducibleComponents
  let points : P ⊕ (irreducibleComponents C ⊕ irreducibleComponents D) → Proj 𝒜 :=
    Sum.elim point (Sum.elim (fun Z => (genericPoints.ofComponent Z).1.1)
      (fun Z => (genericPoints.ofComponent Z).1.1))
  obtain ⟨s, hRegular, hAvoid⟩ :=
    exists_actualProj_regularCut_after_saturation_avoids_finite 𝒜 points hBase
  refine ⟨s, hRegular, fun t => hAvoid (.inl t),
    actualClosedSubspace_dimension_lt_of_noComponent ?_ hDimC ?_,
    actualClosedSubspace_dimension_lt_of_noComponent ?_ hDimD ?_⟩
  · exact (Proj.basicOpen 𝒜 (s : A)).isOpen.isClosed_compl.preimage continuous_subtype_val
  · intro Z hZ hIncl
    let component : irreducibleComponents C := ⟨Z, hZ⟩
    exact hIncl (genericPoints.isGenericPoint_ofComponent component).mem
      (hAvoid (.inr (.inl component)))
  · exact (Proj.basicOpen 𝒜 (s : A)).isOpen.isClosed_compl.preimage continuous_subtype_val
  · intro Z hZ hIncl
    let component : irreducibleComponents D := ⟨Z, hZ⟩
    exact hIncl (genericPoints.isGenericPoint_ofComponent component).mem
      (hAvoid (.inr (.inr component)))

end WP.AlgebraicGeometry
