import Papers.WP.Proof.AlgebraicGeometry.ActualProjRegularCutAfterSaturation
import Papers.WP.Proof.AlgebraicGeometry.ActualProjSingleSectionCartier

/-! A regular section of the actual saturated coordinate ring gives an
effective Cartier cut on the actual original projective scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology

namespace WP.AlgebraicGeometry

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (𝒜 : ℕ → Submodule K A) [GradedRing 𝒜]

/-- Choose an original homogeneous section of a basepoint-free positive
degree. Its exact image in the saturated ring defines a closed immersion
into the original Proj with genuine regular principal ideal equations.
The cut has the original section's exact zero set and lowers the
dimension of the prescribed closed subset. -/
theorem exists_actualProj_cartierCut_after_saturation
    [Infinite K] [IsNoetherianRing A] [NoetherianSpace (Proj 𝒜)] {d : ℕ} (hd : 0 < d)
    (hBasepointFree : ∀ x : Proj 𝒜, ∃ f : 𝒜 d, x ∈ Proj.basicOpen 𝒜 (f : A))
    {C : Set (Proj 𝒜)} (hC : IsClosed C) {n : ℕ} (hDim : topologicalKrullDim C ≤ n) :
    ∃ s : 𝒜 d,
      let q := actualHomogeneousQuotientLinearMk 𝒜 (actualProjIrrelevantTorsionIdeal 𝒜)
      let i := actualProjSingleSectionInclusion (q.2 s.property) ≫
        (actualProjSaturatedLinearIso 𝒜).hom
      IsClosedImmersion i ∧
      (∀ x : Proj 𝒜, ∃ (U : (Proj 𝒜).affineOpens) (r : Γ(Proj 𝒜, U)),
        x ∈ U.val ∧ i.ker.ideal U = Ideal.span {r} ∧
          r ∈ nonZeroDivisorsRight Γ(Proj 𝒜, U)) ∧
      Set.range i = {x : Proj 𝒜 | x ∉ Proj.basicOpen 𝒜 (s : A)} ∧
      topologicalKrullDim {x : C | (x : Proj 𝒜) ∉ Proj.basicOpen 𝒜 (s : A)} < n := by
  let I := actualProjIrrelevantTorsionIdeal 𝒜
  let G := actualProjSaturatedLinearGrade 𝒜
  let q := actualHomogeneousQuotientLinearMk 𝒜 I
  let e := actualProjSaturatedLinearIso 𝒜
  obtain ⟨s, hsReg, hDrop⟩ :=
    exists_actualProj_regularCut_after_saturation 𝒜 d hBasepointFree hC hDim
  let a := q (s : A)
  have ha : a ∈ G d := q.2 s.property
  let j := actualProjSingleSectionInclusion ha
  let : IsClosedImmersion j :=
    actualProjMapOfSurjective_isClosedImmersion _ Ideal.Quotient.mk_surjective
  have hOpen (y : Proj G) (b : A) : y ∈ Proj.basicOpen G (q b) ↔
      e.hom y ∈ Proj.basicOpen 𝒜 b := by
    change y ∈ Proj.basicOpen (actualProjSaturatedLinearGrade 𝒜) (q b) ↔
      y ∈ ((actualProjSaturatedLinearIso 𝒜).hom ⁻¹ᵁ Proj.basicOpen 𝒜 b)
    rw [actualProjSaturatedLinearIso_preimage_basicOpen 𝒜 b]
    rfl
  have hBaseG (y : Proj G) : ∃ f : G d,
      y ∈ Proj.basicOpen G (f : actualProjSaturatedCoordinateRing 𝒜) := by
    obtain ⟨b, hb⟩ := hBasepointFree (e.hom y)
    exact ⟨⟨q (b : A), q.2 b.property⟩, (hOpen y b).mpr hb⟩
  have hCartier := actualProjSingleSection_cartier_charts ha hd hsReg hBaseG
  refine ⟨s, inferInstanceAs (IsClosedImmersion (j ≫ e.hom)),
    actualCartierCharts_comp_iso j e hCartier, ?_, hDrop⟩
  change Set.range (j ≫ e.hom) = _
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    change e.hom (j z) ∉ Proj.basicOpen 𝒜 (s : A)
    have hNot : j z ∉ Proj.basicOpen G (q (s : A)) :=
      (actualProjSingleSection_mem_range_iff ha (j z)).mp (Set.mem_range_self z)
    exact (hOpen (j z) s).not.mp hNot
  · intro hx
    let y := e.inv x
    have hy : e.hom y = x := e.schemeIsoToHomeo.apply_symm_apply x
    have hNot : y ∉ Proj.basicOpen G (q (s : A)) := by
      intro h
      exact hx (hy ▸ (hOpen y s).mp h)
    obtain ⟨z, hz⟩ := (actualProjSingleSection_mem_range_iff ha y).mpr hNot
    exact ⟨z, by
      change e.hom (j z) = x
      rw [hz, hy]⟩

end WP.AlgebraicGeometry
