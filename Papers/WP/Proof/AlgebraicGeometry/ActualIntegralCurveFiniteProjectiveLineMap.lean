import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralCurveProperMap
import Papers.WP.Proof.AlgebraicGeometry.ActualPositivePoleCech
import Papers.WP.Proof.AlgebraicGeometry.ActualPoleGlobalFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualPrincipalCartierPointChart

/-! An original proper integral curve with finite native H¹ and a
rational Cartier point has a finite map to the original projective line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.RelativeP1 WP.Geometry.GroundSections
open WP.AlgebraicGeometry.ProjectiveH1 WP.AlgebraicGeometry.CurveGenus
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

private theorem sectionMorphism_identity_zero (K : Type) [Field K] :
    sectionMorphism (𝟙 (Spec (CommRingCat.of K))) 0 =
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K))) := by
  apply ext_to_Spec
  rw [Scheme.Γ_map_op, Scheme.Γ_map_op, sectionMorphism_coordinates,
    ← Scheme.ΓSpecIso_inv_naturality]
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro a
    change Polynomial.eval₂ (constants (𝟙 (Spec (CommRingCat.of K)))).hom 0 (Polynomial.C a) =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv (Polynomial.eval 0 (Polynomial.C a))
    rw [Polynomial.eval₂_C, Polynomial.eval_C]
    simp [constants]
  · change Polynomial.eval₂ (constants (𝟙 (Spec (CommRingCat.of K)))).hom 0 Polynomial.X =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv (Polynomial.eval 0 Polynomial.X)
    simp

set_option maxHeartbeats 2100000 in
-- Glue the literal reciprocal coordinates, then compare the two real underlying point images.
/-- The original finite map can have a single prescribed rational
Cartier point above the boundary of its finite chart. -/
theorem exists_actualIntegralCurve_finiteProjectiveLineMap_prescribedPole [IsIntegral X]
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    (hDim : topologicalKrullDim X = 1) [Module.Finite K (nativeStructureCohomology q 1)]
    (U : X.Opens) (hU : IsAffineOpen U)
    (j : Spec (CommRingCat.of K) ⟶ U.toScheme) (hj : j ≫ U.ι ≫ q = 𝟙 _)
    (t : Γ(X, U)) (hKer : RingHom.ker (U.topIso.inv ≫ j.appTop).hom = Ideal.span {t}) :
    ∃ e : X ⟶ projectiveLine K, e ≫ lineStructureMorphism K = q ∧ IsFinite e ∧
      (e ⁻¹ᵁ (linePolynomialChart K false).opensRange : Set X) =
        (Set.range (j ≫ U.ι))ᶜ := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let : IsNoetherian X := ⟨⟩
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
  obtain ⟨d, hd, a, f, hPole⟩ := exists_actualPositivePoleEquation q U V hCov t ht
  obtain ⟨g, hAv, ⟨w, hg⟩, hfg⟩ :=
    exists_actualReciprocalPositivePoleCharts U V hCov t ht d a f hPole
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
  let hAU : A ≤ U := X.basicOpen_le _
  have hjU : j' ≫ X.homOfLE hAU = j := by
    apply (cancel_mono U.ι).mp
    rw [Category.assoc, Scheme.homOfLE_ι, hj']
  have htZero : (U.topIso.inv ≫ j.appTop) t = 0 := by
    change (U.topIso.inv ≫ j.appTop).hom t = 0
    rw [← RingHom.mem_ker, hKer]
    exact Ideal.subset_span (Set.mem_singleton t)
  have hAtT : j'.appTop (A.topIso.inv (actualPoleRestrict hAU t)) = 0 := by
    change (actualPoleRestrict hAU ≫ A.topIso.inv ≫ j'.appTop) t = _
    rw [← Category.assoc, ← actualPoleRestrict_appTop, Category.assoc,
      ← Scheme.Hom.comp_appTop, hjU]
    exact htZero
  have hAtG : j'.appTop (A.topIso.inv g) = 0 := by
    rw [hg, map_mul, map_pow, map_mul, map_pow, hAtT, zero_pow hd.ne', zero_mul]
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
  have hInfinity : s ≫ e = p := by
    rw [← hj', Category.assoc, hInv, ← Category.assoc, sectionMorphism_comp, hGround, hAtG,
      sectionMorphism_identity_zero]
    rfl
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
  have hE : E ≫ lineStructureMorphism K = q := by
    change e ≫ pullback.fst (lineStructureMorphism K) (basePoint K K ρ) ≫
      lineStructureMorphism K = q
    rw [pullback.condition]
    have hB : toBase K K ρ ≫ basePoint K K ρ = toBase K K ρ := by
      simpa only [Category.comp_id] using congrArg (fun g => toBase K K ρ ≫ g) hBase
    rw [show pullback.snd (lineStructureMorphism K) (basePoint K K ρ) = toBase K K ρ from rfl,
      hB]
    exact he
  let k := IsLocalRing.closedPoint K
  obtain ⟨x, hx⟩ := properIntegralCurve_has_other_point hDim (s k)
  have hxV : x ∈ V := by
    rintro ⟨c, hc⟩
    exact hx (hc.symm.trans (congrArg s (Subsingleton.elim c k)))
  have hImage : e x ∈ (polynomialChart K K ρ false).opensRange := by
    refine ⟨sectionMorphism (V.ι ≫ q) (V.topIso.inv f) ⟨x, hxV⟩, ?_⟩
    exact (congrArg (fun u : V.toScheme ⟶ Line K K ρ => u ⟨x, hxV⟩) hFinite).symm
  have hMark : e (s k) = p k :=
    congrArg (fun u : Spec (CommRingCat.of K) ⟶ Line K K ρ => u k) hInfinity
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
  let : IsIntegral (projectiveLine K) :=
    WP.Geometry.ProjectiveLineGeometry.projectiveLine_integral K
  have hP := (line_dimension K).le
  let : IsDominant E := actualIntegralCurve_properNonconstant_isDominant E hP hDistinct
  refine ⟨E, hE, actualIntegralCurve_properDominant_isFinite E hDim.le hP
    ⟨_, _, hDistinct⟩, ?_⟩
  change ((e ≫ toLine K K ρ) ⁻¹ᵁ (linePolynomialChart K false).opensRange : Set X) =
    (Set.range s)ᶜ
  rw [Scheme.Hom.comp_preimage, ← polynomialChart_range K K ρ false]
  ext y
  change e y ∈ (polynomialChart K K ρ false).opensRange ↔ y ∈ V
  constructor
  · intro hy
    rintro ⟨c, rfl⟩
    have hc : e (s c) = p c :=
      congrArg (fun u : Spec (CommRingCat.of K) ⟶ Line K K ρ => u c) hInfinity
    have hmiss : p c ∈ Set.range (chartMark K K ρ true 0) := Set.mem_range_self c
    rw [zero_chartMark_range] at hmiss
    exact hmiss (hc ▸ hy)
  · intro hy
    refine ⟨sectionMorphism (V.ι ≫ q) (V.topIso.inv f) ⟨y, hy⟩, ?_⟩
    exact (congrArg (fun u : V.toScheme ⟶ Line K K ρ => u ⟨y, hy⟩) hFinite).symm

/-- Every actual proper integral curve of dimension one with finite native
first cohomology and an actual rational Cartier point has a finite map to
the original projective line over its own field. -/
theorem exists_actualIntegralCurve_finiteProjectiveLineMap_of_cartierPoint [IsIntegral X]
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    (hDim : topologicalKrullDim X = 1) [Module.Finite K (nativeStructureCohomology q 1)]
    (U : X.Opens) (hU : IsAffineOpen U)
    (j : Spec (CommRingCat.of K) ⟶ U.toScheme) (hj : j ≫ U.ι ≫ q = 𝟙 _)
    (t : Γ(X, U)) (hKer : RingHom.ker (U.topIso.inv ≫ j.appTop).hom = Ideal.span {t}) :
    ∃ e : X ⟶ projectiveLine K, e ≫ lineStructureMorphism K = q ∧ IsFinite e := by
  obtain ⟨e, he, hFin, _⟩ :=
    exists_actualIntegralCurve_finiteProjectiveLineMap_prescribedPole q hDim U hU j hj t hKer
  exact ⟨e, he, hFin⟩

/-- The actual complement of an original rational Cartier point on the
proper integral curve is affine. -/
theorem actualIntegralCurve_cartierPoint_complement_isAffine [IsIntegral X]
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    (hDim : topologicalKrullDim X = 1) [Module.Finite K (nativeStructureCohomology q 1)]
    (U : X.Opens) (hU : IsAffineOpen U)
    (j : Spec (CommRingCat.of K) ⟶ U.toScheme) (hj : j ≫ U.ι ≫ q = 𝟙 _)
    (t : Γ(X, U)) (hKer : RingHom.ker (U.topIso.inv ≫ j.appTop).hom = Ideal.span {t}) :
    IsAffineOpen (⟨(Set.range (j ≫ U.ι))ᶜ, (isClosedImmersion_of_comp_eq_id q
      (j ≫ U.ι) hj).isClosedEmbedding.isClosed_range.isOpen_compl⟩ : X.Opens) := by
  obtain ⟨e, _, hFin, hPre⟩ :=
    exists_actualIntegralCurve_finiteProjectiveLineMap_prescribedPole q hDim U hU j hj t hKer
  have := hFin
  have h := (isAffineOpen_opensRange (linePolynomialChart K false)).preimage e
  convert h using 1
  apply SetLike.coe_injective
  exact hPre.symm

end WP.AlgebraicGeometry.MarkedCurves
