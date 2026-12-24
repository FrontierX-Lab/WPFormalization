import Papers.WP.Proof.AlgebraicGeometry.ActualProjSaturatedCartierCut

/-! The actual saturated Cartier residual still has the original
basepoint-free homogeneous system and can be cut again. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology

namespace WP.AlgebraicGeometry

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (𝒜 : ℕ → Submodule K A) [GradedRing 𝒜]

/-- In the actual two-step quotient, the inverse image of an original
basic open is the basic open of the image of the same homogeneous element. -/
theorem actualProjSaturatedResidual_preimage_basicOpen [IsNoetherianRing A]
    {d : ℕ} (s : 𝒜 d) (a : A) :
    let G := actualProjSaturatedLinearGrade 𝒜
    let q := actualHomogeneousQuotientLinearMk 𝒜 (actualProjIrrelevantTorsionIdeal 𝒜)
    let J := actualProjSingleSectionIdeal (q.2 s.property)
    let T := actualHomogeneousQuotientLinearGrade G J
    let q' := actualHomogeneousQuotientLinearMk G J
    let i := (actualHomogeneousQuotientLinearProjIso G J).hom ≫
      (actualProjSingleSectionInclusion (q.2 s.property) ≫ (actualProjSaturatedLinearIso 𝒜).hom)
    i ⁻¹ᵁ Proj.basicOpen 𝒜 a = Proj.basicOpen T (q' (q a)) := by
  let G := actualProjSaturatedLinearGrade 𝒜
  let q := actualHomogeneousQuotientLinearMk 𝒜 (actualProjIrrelevantTorsionIdeal 𝒜)
  let J := actualProjSingleSectionIdeal (q.2 s.property)
  let T := actualHomogeneousQuotientLinearGrade G J
  let q' := actualHomogeneousQuotientLinearMk G J
  let j := actualProjMapOfSurjective q' Ideal.Quotient.mk_surjective
  let e := actualProjSaturatedLinearIso 𝒜
  let l := actualHomogeneousQuotientLinearProjIso G J
  let i₀ := actualProjSingleSectionInclusion (q.2 s.property)
  have hComp : l.hom ≫ (i₀ ≫ e.hom) = j ≫ e.hom := by
    change l.hom ≫ (actualProjMapOfSurjective (actualHomogeneousQuotientMk G J)
      Ideal.Quotient.mk_surjective ≫ e.hom) = _
    rw [← Category.assoc, actualHomogeneousQuotientLinearProjIso_hom_comp G J]
  change (l.hom ≫ (i₀ ≫ e.hom)) ⁻¹ᵁ Proj.basicOpen 𝒜 a = Proj.basicOpen T (q' (q a))
  calc
    _ = j ⁻¹ᵁ (e.hom ⁻¹ᵁ Proj.basicOpen 𝒜 a) := by rw [hComp, Scheme.Hom.comp_preimage]
    _ = j ⁻¹ᵁ Proj.basicOpen G (q a) :=
      congrArg (fun U : (Proj G).Opens => j ⁻¹ᵁ U)
        (actualProjSaturatedLinearIso_preimage_basicOpen 𝒜 a)
    _ = _ := Proj.map_preimage_basicOpen q' _ (q a)

/-- With the actual (K)-linear grading on the residual quotient,
the Cartier step strictly decreases the dimension, preserves the exact
cut ideal and keeps the same fixed-degree basepoint-free system. -/
theorem exists_actualProj_saturatedCartier_residual
    [Infinite K] [IsNoetherianRing A] [NoetherianSpace (Proj 𝒜)] {d n : ℕ} (hd : 0 < d)
    (hBasepointFree : ∀ x : Proj 𝒜, ∃ a : 𝒜 d, x ∈ Proj.basicOpen 𝒜 (a : A))
    (hDim : topologicalKrullDim (Proj 𝒜) ≤ n) :
    ∃ s : 𝒜 d,
      let G := actualProjSaturatedLinearGrade 𝒜
      let q := actualHomogeneousQuotientLinearMk 𝒜 (actualProjIrrelevantTorsionIdeal 𝒜)
      let J := actualProjSingleSectionIdeal (q.2 s.property)
      let T := actualHomogeneousQuotientLinearGrade G J
      let q' := actualHomogeneousQuotientLinearMk G J
      let i := (actualHomogeneousQuotientLinearProjIso G J).hom ≫
        (actualProjSingleSectionInclusion (q.2 s.property) ≫ (actualProjSaturatedLinearIso 𝒜).hom)
      IsClosedImmersion i ∧ NoetherianSpace (Proj T) ∧ topologicalKrullDim (Proj T) < n ∧
      (∀ x : Proj 𝒜, ∃ (U : (Proj 𝒜).affineOpens) (r : Γ(Proj 𝒜, U)),
        x ∈ U.val ∧ i.ker.ideal U = Ideal.span {r} ∧
          r ∈ nonZeroDivisorsRight Γ(Proj 𝒜, U)) ∧
      Set.range i = {x : Proj 𝒜 | x ∉ Proj.basicOpen 𝒜 (s : A)} ∧
      ∀ x : Proj T, ∃ a : 𝒜 d, x ∈ Proj.basicOpen T (q' (q (a : A))) := by
  have hUnivDim : topologicalKrullDim (Set.univ : Set (Proj 𝒜)) ≤ n :=
    IsInducing.subtypeVal.topologicalKrullDim_le.trans hDim
  obtain ⟨s, hRawClosed, hRawCharts, hRawRange, hDrop⟩ :=
    exists_actualProj_cartierCut_after_saturation 𝒜 hd hBasepointFree isClosed_univ hUnivDim
  let G := actualProjSaturatedLinearGrade 𝒜
  let q := actualHomogeneousQuotientLinearMk 𝒜 (actualProjIrrelevantTorsionIdeal 𝒜)
  let J := actualProjSingleSectionIdeal (q.2 s.property)
  let T := actualHomogeneousQuotientLinearGrade G J
  let q' := actualHomogeneousQuotientLinearMk G J
  let l := actualHomogeneousQuotientLinearProjIso G J
  let i₀ := actualProjSingleSectionInclusion (q.2 s.property) ≫ (actualProjSaturatedLinearIso 𝒜).hom
  let i := l.hom ≫ i₀
  let : IsClosedImmersion i₀ := hRawClosed
  have hClosed : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (l.hom ≫ i₀))
  have hEmbedding : IsInducing (fun x : Proj T => i x) := hClosed.isClosedEmbedding.isInducing
  have hRange : Set.range i = {x : Proj 𝒜 | x ∉ Proj.basicOpen 𝒜 (s : A)} :=
    (l.hom.homeomorph.surjective.range_comp (fun x => i₀ x)).trans hRawRange
  let C := {x : (Set.univ : Set (Proj 𝒜)) | (x : Proj 𝒜) ∉ Proj.basicOpen 𝒜 (s : A)}
  let toC (x : Proj T) : C :=
    ⟨⟨i x, Set.mem_univ _⟩, (Set.ext_iff.mp hRange (i x)).mp (Set.mem_range_self x)⟩
  let toX (x : C) : Proj 𝒜 := x.1.1
  have hToX : IsInducing toX := IsInducing.subtypeVal.comp IsInducing.subtypeVal
  have hToC : IsInducing toC := (hToX.of_comp_iff (f := toC)).mp hEmbedding
  have hKer : i.ker = i₀.ker := Scheme.Hom.ker_comp_of_isIso l.hom i₀
  refine ⟨s, hClosed, hEmbedding.noetherianSpace, hToC.topologicalKrullDim_le.trans_lt hDrop,
    ?_, hRange, ?_⟩
  · intro x
    obtain ⟨U, r, hx, hIdeal, hRegular⟩ := hRawCharts x
    exact ⟨U, r, hx, hKer.symm ▸ hIdeal, hRegular⟩
  · intro x
    obtain ⟨a, ha⟩ := hBasepointFree (i x)
    have h : x ∈ i ⁻¹ᵁ Proj.basicOpen 𝒜 (a : A) := ha
    have hPre := actualProjSaturatedResidual_preimage_basicOpen 𝒜 s (a : A)
    exact ⟨a, hPre ▸ h⟩

end WP.AlgebraicGeometry
