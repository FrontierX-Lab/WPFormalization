import Papers.WP.Proof.AlgebraicGeometry.ActualProjSaturatedCartierResidual

/-! A specified regular equation gives the actual residual. This permits
the same equation to be chosen using several supports simultaneously. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology

namespace WP.AlgebraicGeometry

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] [IsNoetherianRing A]
    (𝒜 : ℕ → Submodule K A) [GradedRing 𝒜]

/-- A regular positive-degree equation selected on the original Proj induces
a closed immersion with the exact regular chart ideals and original zero set. -/
theorem actualProjSaturatedResidual_specifiedCartier
    {d : ℕ} (s : 𝒜 d) (hd : 0 < d)
    (hReg : IsRegular (Ideal.Quotient.mk (actualProjIrrelevantTorsionIdeal 𝒜).toIdeal (s : A)))
    (hBase : ∀ x : Proj 𝒜, ∃ a : 𝒜 d, x ∈ Proj.basicOpen 𝒜 (a : A)) :
    let G := actualProjSaturatedLinearGrade 𝒜
    let q := actualHomogeneousQuotientLinearMk 𝒜 (actualProjIrrelevantTorsionIdeal 𝒜)
    let J := actualProjSingleSectionIdeal (q.2 s.property)
    let T := actualHomogeneousQuotientLinearGrade G J
    let i := (actualHomogeneousQuotientLinearProjIso G J).hom ≫
      (actualProjSingleSectionInclusion (q.2 s.property) ≫ (actualProjSaturatedLinearIso 𝒜).hom)
    IsClosedImmersion i ∧
      (∀ x : Proj 𝒜, ∃ (U : (Proj 𝒜).affineOpens) (r : Γ(Proj 𝒜, U)),
        x ∈ U.val ∧ i.ker.ideal U = Ideal.span {r} ∧
        r ∈ nonZeroDivisorsRight Γ(Proj 𝒜, U)) ∧
      Set.range i = {x : Proj 𝒜 | x ∉ Proj.basicOpen 𝒜 (s : A)} ∧
      ∀ x : Proj T, ∃ a : T d, x ∈ Proj.basicOpen T (a : _) := by
  let G := actualProjSaturatedLinearGrade 𝒜
  let q := actualHomogeneousQuotientLinearMk 𝒜 (actualProjIrrelevantTorsionIdeal 𝒜)
  let e := actualProjSaturatedLinearIso 𝒜
  let J := actualProjSingleSectionIdeal (q.2 s.property)
  let T := actualHomogeneousQuotientLinearGrade G J
  let q' := actualHomogeneousQuotientLinearMk G J
  let l := actualHomogeneousQuotientLinearProjIso G J
  let j := actualProjSingleSectionInclusion (q.2 s.property)
  let i := l.hom ≫ (j ≫ e.hom)
  let : IsClosedImmersion j :=
    actualProjMapOfSurjective_isClosedImmersion _ Ideal.Quotient.mk_surjective
  have hOpen (x : Proj G) (a : A) :
      x ∈ Proj.basicOpen G (q a) ↔ e.hom x ∈ Proj.basicOpen 𝒜 a := by
    change x ∈ Proj.basicOpen G (q a) ↔ x ∈ e.hom ⁻¹ᵁ Proj.basicOpen 𝒜 a
    rw [actualProjSaturatedLinearIso_preimage_basicOpen 𝒜 a]
    rfl
  have hBaseG (x : Proj G) : ∃ a : G d,
      x ∈ Proj.basicOpen G (a : actualProjSaturatedCoordinateRing 𝒜) := by
    obtain ⟨a, ha⟩ := hBase (e.hom x)
    exact ⟨⟨q a.val, q.2 a.property⟩, (hOpen x a.val).mpr ha⟩
  have hC := actualProjSingleSection_cartier_charts (q.2 s.property) hd hReg hBaseG
  have hChart := actualCartierCharts_comp_iso j e hC
  have hKer : i.ker = (j ≫ e.hom).ker := Scheme.Hom.ker_comp_of_isIso l.hom (j ≫ e.hom)
  have hNot (z : Proj G) := (hOpen z (s : A)).not
  have hRange : Set.range (j ≫ e.hom) = {x : Proj 𝒜 | x ∉ Proj.basicOpen 𝒜 (s : A)} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      change e.hom (j z) ∉ Proj.basicOpen 𝒜 (s : A)
      exact (hNot (j z)).mp ((actualProjSingleSection_mem_range_iff (q.2 s.property)
        (j z)).mp (Set.mem_range_self z))
    · intro hx
      let y := e.inv x
      have hy : e.hom y = x := e.schemeIsoToHomeo.apply_symm_apply x
      obtain ⟨z, hz⟩ := (actualProjSingleSection_mem_range_iff (q.2 s.property) y).mpr
        ((hNot y).mpr (hy.symm ▸ hx))
      exact ⟨z, by
        change e.hom (j z) = x
        rw [hz, hy]⟩
  refine ⟨inferInstanceAs (IsClosedImmersion i), ?_,
    (l.hom.homeomorph.surjective.range_comp (fun x => (j ≫ e.hom) x)).trans hRange, ?_⟩
  · intro x
    obtain ⟨U, r, hx, hIdeal, hr⟩ := hChart x
    exact ⟨U, r, hx, hKer.symm ▸ hIdeal, hr⟩
  · intro x
    obtain ⟨a, ha⟩ := hBase (i x)
    have h : x ∈ i ⁻¹ᵁ Proj.basicOpen 𝒜 a.val := ha
    refine ⟨⟨q' (q a.val), q'.2 (q.2 a.property)⟩, ?_⟩
    exact actualProjSaturatedResidual_preimage_basicOpen 𝒜 s a.val ▸ h

/-- Pulling a closed support to this residual does not increase the
dimension of its intersection with the specified zero set. -/
theorem actualProjSaturatedResidual_preimage_dimension_le
    {d : ℕ} (s : 𝒜 d) {C : Set (Proj 𝒜)} :
    let G := actualProjSaturatedLinearGrade 𝒜
    let q := actualHomogeneousQuotientLinearMk 𝒜 (actualProjIrrelevantTorsionIdeal 𝒜)
    let J := actualProjSingleSectionIdeal (q.2 s.property)
    let i := (actualHomogeneousQuotientLinearProjIso G J).hom ≫
      (actualProjSingleSectionInclusion (q.2 s.property) ≫ (actualProjSaturatedLinearIso 𝒜).hom)
    IsClosedImmersion i → Set.range i = {x : Proj 𝒜 | x ∉ Proj.basicOpen 𝒜 (s : A)} →
      topologicalKrullDim (i ⁻¹' C) ≤
        topologicalKrullDim {x : C | (x : Proj 𝒜) ∉ Proj.basicOpen 𝒜 (s : A)} := by
  dsimp only
  intro hClosed hRange
  let G := actualProjSaturatedLinearGrade 𝒜
  let q := actualHomogeneousQuotientLinearMk 𝒜 (actualProjIrrelevantTorsionIdeal 𝒜)
  let J := actualProjSingleSectionIdeal (q.2 s.property)
  let i := (actualHomogeneousQuotientLinearProjIso G J).hom ≫
    (actualProjSingleSectionInclusion (q.2 s.property) ≫ (actualProjSaturatedLinearIso 𝒜).hom)
  let D := {x : C | (x : Proj 𝒜) ∉ Proj.basicOpen 𝒜 (s : A)}
  let toD (x : i ⁻¹' C) : D :=
    ⟨⟨i x.val, x.property⟩, (Set.ext_iff.mp hRange _).mp (Set.mem_range_self x.val)⟩
  have hVal : IsInducing (fun x : D => (x.val : Proj 𝒜)) :=
    IsInducing.subtypeVal.comp IsInducing.subtypeVal
  have hComp : IsInducing (fun x : i ⁻¹' C => i x.val) :=
    hClosed.isClosedEmbedding.isInducing.comp IsInducing.subtypeVal
  exact ((hVal.of_comp_iff (f := toD)).mp hComp).topologicalKrullDim_le

end WP.AlgebraicGeometry
