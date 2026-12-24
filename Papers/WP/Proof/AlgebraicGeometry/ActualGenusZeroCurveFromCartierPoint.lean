import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralCurveProperMap
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineZeroFibreCartierPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualPoleGlobalFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualPrincipalCartierPointChart

/-! The original genus-zero integral curve with one rational Cartier
point is isomorphic over its ground field to the original projective line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.RelativeP1 WP.Geometry.GroundSections
open WP.AlgebraicGeometry.ProjectiveH1
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}}

private theorem reciprocalSections_pullback (A V : X.Opens) (g : Γ(X, A)) (f : Γ(X, V))
    (h : actualPoleRestrict (show A ⊓ V ≤ A from inf_le_left) g *
      actualPoleRestrict (show A ⊓ V ≤ V from inf_le_right) f = 1) :
    (pullback.fst A.ι V.ι).appTop (A.topIso.inv g) *
      (pullback.snd A.ι V.ι).appTop (V.topIso.inv f) = 1 := by
  let H := isPullback_opens_inf A V
  let i := H.isoPullback.hom
  apply (ConcreteCategory.bijective_of_isIso i.appTop).injective
  rw [map_mul, map_one]
  have h₁ := congrArg (fun v : Γ(X, A) ⟶ Γ((A ⊓ V).toScheme, ⊤) => v g)
    (actualPoleRestrict_appTop (show A ⊓ V ≤ A from inf_le_left))
  have h₂ := congrArg (fun v : Γ(X, V) ⟶ Γ((A ⊓ V).toScheme, ⊤) => v f)
    (actualPoleRestrict_appTop (show A ⊓ V ≤ V from inf_le_right))
  change (X.homOfLE (show A ⊓ V ≤ A from inf_le_left)).appTop (A.topIso.inv g) =
    (A ⊓ V).topIso.inv (actualPoleRestrict inf_le_left g) at h₁
  change (X.homOfLE (show A ⊓ V ≤ V from inf_le_right)).appTop (V.topIso.inv f) =
    (A ⊓ V).topIso.inv (actualPoleRestrict inf_le_right f) at h₂
  have e₁ : i.appTop ((pullback.fst A.ι V.ι).appTop (A.topIso.inv g)) =
      (X.homOfLE (show A ⊓ V ≤ A from inf_le_left)).appTop (A.topIso.inv g) := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
    exact congrArg (fun m : (A ⊓ V).toScheme ⟶ A.toScheme => m.appTop (A.topIso.inv g))
      H.isoPullback_hom_fst
  have e₂ : i.appTop ((pullback.snd A.ι V.ι).appTop (V.topIso.inv f)) =
      (X.homOfLE (show A ⊓ V ≤ V from inf_le_right)).appTop (V.topIso.inv f) := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
    exact congrArg (fun m : (A ⊓ V).toScheme ⟶ V.toScheme => m.appTop (V.topIso.inv f))
      H.isoPullback_hom_snd
  rw [e₁, e₂, h₁, h₂, ← map_mul, h, map_one]

private theorem properIntegralCurve_has_other_point [IsIntegral X]
    (hDim : topologicalKrullDim X = 1) (x : X) : ∃ x' : X, x' ≠ x := by
  by_contra! h
  let : Subsingleton ↥X := ⟨fun y z => (h y).trans (h z).symm⟩
  have h₀ := topologicalKrullDim_zero_of_discreteTopology ↥X
  rw [hDim] at h₀
  norm_num at h₀

/-- A proper integral genus-zero curve of dimension one with an actual
rational point whose ideal is principal in an affine neighborhood is the
original projective line over its own ground field. -/
theorem exists_actualGenusZeroCurve_projectiveLineIso_of_cartierPoint [IsIntegral X]
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    (hDim : topologicalKrullDim X = 1)
    (hVanishing : letI := structureHasExt X; Subsingleton ((structureAb X).H 1))
    (U : X.Opens) (hU : IsAffineOpen U)
    (j : Spec (CommRingCat.of K) ⟶ U.toScheme) (hj : j ≫ U.ι ≫ q = 𝟙 _)
    (t : Γ(X, U)) (hKer : RingHom.ker (U.topIso.inv ≫ j.appTop).hom = Ideal.span {t}) :
    ∃ e : X ≅ projectiveLine K, e.hom ≫ lineStructureMorphism K = q := by
  let s := j ≫ U.ι
  have hs : s ≫ q = 𝟙 _ := by simpa [s, Category.assoc] using hj
  let : IsClosedImmersion s := isClosedImmersion_of_comp_eq_id q s hs
  let V : X.Opens := ⟨(Set.range s)ᶜ, s.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hCov : U ⊔ V = ⊤ := by
    apply top_unique
    intro x _
    by_cases h : x ∈ Set.range s
    · obtain ⟨p, rfl⟩ := h
      exact Or.inl (j p).property
    · exact Or.inr h
  have ht : X.basicOpen t = U ⊓ V :=
    actualRationalPoint_basicOpen_eq_complement hU j s rfl t hKer
  obtain ⟨a, f, g, hAv, ⟨w, hg⟩, hfg⟩ :=
    exists_actualSimplePoleSections U V hCov t ht hVanishing
  let A := X.basicOpen (1 + t * a)
  have hAff : IsAffineOpen A := hU.basicOpen _
  have hA : Set.range s ⊆ Set.range A.ι := by
    rintro _ ⟨p, rfl⟩
    have h : s p ∈ A ⊔ V := hAv.symm ▸ Set.mem_univ _
    refine ⟨⟨s p, ?_⟩, rfl⟩
    exact h.resolve_right (fun hv => hv (Set.mem_range_self p))
  let j' := IsOpenImmersion.lift A.ι s hA
  have hj' : j' ≫ A.ι = s := IsOpenImmersion.lift_fac _ _ _
  have hGround : j' ≫ (A.ι ≫ q) = 𝟙 _ := by rw [← Category.assoc, hj', hs]
  let : IsAffine A.toScheme := hAff
  have hLocal := actualAffineSectionMorphism_zero_isPullback (A.ι ≫ q) j' hGround
    (A.topIso.inv g) (actualRationalPoint_kernelOnSmallerAffineOpen hU hAff
      (X.basicOpen_le _) j j' s rfl hj' t hKer g w hg)
  let ρ := Polynomial.evalRingHom (0 : K)
  let W : Bool → X.Opens := fun b => if b then A else V
  let c : ∀ b, Γ((W b).toScheme, ⊤)
    | false => V.topIso.inv f
    | true => A.topIso.inv g
  have hReciprocal : (pullback.fst (W false).ι (W true).ι).appTop (c false) *
      (pullback.snd (W false).ι (W true).ι).appTop (c true) = 1 := by
    have H := reciprocalSections_pullback A V g f hfg
    apply (ConcreteCategory.bijective_of_isIso (pullbackSymmetry V.ι A.ι).inv.appTop).injective
    change (pullbackSymmetry V.ι A.ι).inv.appTop
      ((pullback.fst V.ι A.ι).appTop (V.topIso.inv f) *
        (pullback.snd V.ι A.ι).appTop (A.topIso.inv g)) = _
    rw [map_mul, map_one]
    have e₁ : (pullbackSymmetry V.ι A.ι).inv.appTop
        ((pullback.fst V.ι A.ι).appTop (V.topIso.inv f)) =
        (pullback.snd A.ι V.ι).appTop (V.topIso.inv f) := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, pullbackSymmetry_inv_comp_fst]
    have e₂ : (pullbackSymmetry V.ι A.ι).inv.appTop
        ((pullback.snd V.ι A.ι).appTop (A.topIso.inv g)) =
        (pullback.fst A.ι V.ι).appTop (A.topIso.inv g) := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, pullbackSymmetry_inv_comp_snd]
    rw [e₁, e₂, mul_comm]
    exact H
  obtain ⟨e, ⟨he, hCharts⟩, _⟩ :=
    existsUnique_relativeMorphism_of_reciprocalSections K K ρ q W c
      (by simpa [W, sup_comm] using hAv) hReciprocal
  have hInv : A.ι ≫ e = sectionMorphism (A.ι ≫ q) (A.topIso.inv g) ≫
      polynomialChart K K ρ true := hCharts true
  have hFinite : V.ι ≫ e = sectionMorphism (V.ι ≫ q) (V.topIso.inv f) ≫
      polynomialChart K K ρ false := hCharts false
  let p := chartMark K K ρ true 0
  have hFibre := actualRelativeLine_infinityFibre_of_localZero ρ e A V hAv
    (sectionMorphism (A.ι ≫ q) (A.topIso.inv g))
    (sectionMorphism (V.ι ≫ q) (V.topIso.inv f)) hInv hFinite j' hLocal
  have hBase : basePoint K K ρ = 𝟙 _ := by
    rw [basePoint, ← Spec.map_id]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro k
    exact Polynomial.eval_C
  have hToLine : IsIso (toLine K K ρ) := by
    change IsIso (pullback.fst (lineStructureMorphism K) (basePoint K K ρ))
    rw [hBase]
    infer_instance
  let : IsIso (toLine K K ρ) := hToLine
  let E := e ≫ toLine K K ρ
  let P := p ≫ toLine K K ρ
  have hE : E ≫ lineStructureMorphism K = q := by
    change e ≫ pullback.fst (lineStructureMorphism K) (basePoint K K ρ) ≫
      lineStructureMorphism K = q
    rw [pullback.condition]
    have hB : toBase K K ρ ≫ basePoint K K ρ = toBase K K ρ := by
      simpa only [Category.comp_id] using congrArg (fun g => toBase K K ρ ≫ g) hBase
    rw [show pullback.snd (lineStructureMorphism K) (basePoint K K ρ) = toBase K K ρ from rfl,
      hB]
    exact he
  have hOriginalFibre : IsPullback (j' ≫ A.ι) (𝟙 _) E P := by
    exact hFibre.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso (toLine K K ρ))
      (by simp) (by simp) (by simp [E]) (by simp [P, p])
  let : IsIso ((hOriginalFibre.isoPullback).hom ≫ pullback.snd E P) := by
    rw [hOriginalFibre.isoPullback_hom_snd]
    infer_instance
  let : IsIso (pullback.snd E P) :=
    IsIso.of_isIso_comp_left hOriginalFibre.isoPullback.hom _
  let k := IsLocalRing.closedPoint K
  obtain ⟨x, hx⟩ := properIntegralCurve_has_other_point hDim (s k)
  have hxV : x ∈ V := by
    rintro ⟨c, hc⟩
    exact hx (hc.symm.trans (congrArg s (Subsingleton.elim c k)))
  have hImage : e x ∈ (polynomialChart K K ρ false).opensRange := by
    refine ⟨sectionMorphism (V.ι ≫ q) (V.topIso.inv f) ⟨x, hxV⟩, ?_⟩
    exact (congrArg (fun u : V.toScheme ⟶ Line K K ρ => u ⟨x, hxV⟩) hFinite).symm
  have hMark : e (s k) = p k := by
    have h := congrArg (fun u : Spec (CommRingCat.of K) ⟶ Line K K ρ => u k) hFibre.w
    rw [hj'] at h
    exact h
  have hDistinct : E x ≠ E (s k) := by
    intro hh
    have heq := (toLine K K ρ).isOpenEmbedding.injective hh
    change e x = e (s k) at heq
    rw [hMark] at heq
    have hmiss : p k ∈ Set.range (chartMark K K ρ true 0) := Set.mem_range_self k
    rw [zero_chartMark_range] at hmiss
    exact hmiss (heq ▸ hImage)
  let : IsProper (lineStructureMorphism K) :=
    WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  let : IsProper (E ≫ lineStructureMorphism K) := hE.symm ▸ ‹IsProper q›
  let : IsProper E := IsProper.of_comp E (lineStructureMorphism K)
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let : IsNoetherian X := ⟨⟩
  let : IsIso E := actualIntegralCurve_toProjectiveLine_isIso_of_fibre K K E hDim.le hDistinct P
  exact ⟨asIso E, hE⟩

end WP.AlgebraicGeometry.MarkedCurves
