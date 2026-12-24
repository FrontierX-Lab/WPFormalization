import Papers.WP.Proof.Geometry.ActualClosedIdealFrameProductOnAffine
import Papers.WP.Proof.Geometry.ActualClosedIdealMultiplicationSections
import Papers.WP.Proof.Geometry.ActualModuleHomSheafFramedAffineIsomorphism
import Papers.WP.Proof.Geometry.ActualModuleHomSheafCurryingIso

/-! The iterated Hom of actual divisor ideals equals the Hom of their
literal product ideal when the first original divisor is Cartier. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.ModuleHomSheaf
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.BaseChange
open WP.Geometry.OriginalMarkedCartier (span_comap_equiv)

namespace WP.Geometry.SectionConormal

private theorem closedIdeal_affineFrame {D X : Scheme.{0}} (d : D ⟶ X) [IsClosedImmersion d]
    (U : X.affineOpens) (r : Γ(X, U.val)) (hr : d.ker.ideal U = Ideal.span {r})
    (hReg : r ∈ nonZeroDivisorsRight Γ(X, U.val)) :
    Nonempty ((ideal d).restrict U.val.ι ≅ unit U.val.toScheme) := by
  let j := U.val.ι
  let W : U.val.toScheme.affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let V : X.affineOpens := ⟨j ''ᵁ W, W.property.image_of_isOpenImmersion j⟩
  have hV : V = U := Subtype.ext ((j.image_top_eq_opensRange).trans U.val.opensRange_ι)
  have hP : ∃ z : Γ(X, V.val), d.ker.ideal V = Ideal.span {z} ∧
      z ∈ nonZeroDivisorsRight Γ(X, V.val) := by
    rw [hV]
    exact ⟨r, hr, hReg⟩
  obtain ⟨z, hz, hZ⟩ := hP
  let e := (j.appIso (⊤ : U.val.toScheme.Opens)).symm.commRingCatIsoToRingEquiv
  let a := e.symm z
  have ha : (d.ker.comap j).ideal W = Ideal.span {a} := by
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
    change (d.ker.ideal V).comap e.toRingHom = _
    rw [hz]
    exact span_comap_equiv e z
  have hRight : IsRightRegular a := isRightRegular_iff_mem_nonZeroDivisorsRight.mpr (by
    intro t ht
    apply e.injective
    rw [map_zero]
    apply hZ (e t)
    rw [← e.apply_symm_apply z, ← map_mul, ht, map_zero])
  have hRegular : IsRegular a := ⟨hRight.left_of_commute (fun _ => Commute.all _ _), hRight⟩
  exact ⟨(principalChartKernelIso d j a ha hRegular).symm⟩

variable {X A B C : Scheme.{0}} (σ : A ⟶ X) (τ : B ⟶ X) (δ : C ⟶ X)
  [IsClosedImmersion σ] [IsClosedImmersion τ] [IsClosedImmersion δ]
  (hProduct : δ.ker = σ.ker * τ.ker)

private abbrev μ := actualClosedIdealProductSections σ τ δ hProduct
private abbrev μr {U V : X.Opens} (h : V ≤ U) (a : Γ(ideal σ, U)) (b : Γ(ideal τ, U)) :=
  actualClosedIdealProductSections_restrict σ τ δ hProduct h a b

set_option maxRecDepth 3200 in
set_option maxHeartbeats 4600000 in
-- Apply genuine currying on the basis of original regular marked Cartier frames.
/-- The Hom of the actual product ideal is the iterated Hom of its
two factors if the first factor has original regular Cartier equations. -/
def actualClosedIdealProductHomSheafIso (M : X.Modules)
    (hCartier : ∀ x : X, ∃ (U : X.affineOpens) (r : Γ(X, U.val)),
      x ∈ U.val ∧ σ.ker.ideal U = Ideal.span {r} ∧ r ∈ nonZeroDivisorsRight Γ(X, U.val)) :
    homSheaf X (ideal δ) M ≅ homSheaf X (ideal σ) (homSheaf X (ideal τ) M) := by
  classical
  let I := {V : X.affineOpens // Nonempty ((ideal σ).over V.val ≅ (unit X).over V.val)}
  let U : I → X.Opens := fun V ↦ V.val.val
  let e (i : I) := i.property.some
  let c := actualBilinearSectionCurry X (ideal σ) (ideal τ) (ideal δ) M
    (μ σ τ δ hProduct) (μr σ τ δ hProduct)
  have hBasis : Opens.IsBasis (Set.range U) := by
    rw [Opens.isBasis_iff_nbhd]
    intro W x hx
    obtain ⟨V₀,g,hx₀,hg,hRegular⟩ := hCartier x
    obtain ⟨d,hVW,hxv⟩ := V₀.property.exists_basicOpen_le (⟨x,hx⟩ : W) hx₀
    let V : X.affineOpens := ⟨X.basicOpen d, V₀.property.basicOpen d⟩
    let hV₀ : V.val ≤ V₀.val := X.basicOpen_le d
    let res := (X.presheaf.map (homOfLE hV₀).op).hom
    letI : Algebra Γ(X, V₀.val) Γ(X, V.val) := res.toAlgebra
    letI : IsLocalization.Away d Γ(X, V.val) := V₀.property.isLocalization_basicOpen d
    have hSpan : σ.ker.ideal V = Ideal.span {res g} := by
      rw [← σ.ker.map_ideal (U := V) hV₀, hg]
      change (Ideal.span {g}).map res = _
      rw [Ideal.map_span, Set.image_singleton]
    have hReg : res g ∈ nonZeroDivisorsRight Γ(X, V.val) := by
      rw [nonZeroDivisorsRight_eq_nonZeroDivisors] at hRegular ⊢
      exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers d) Γ(X, V.val) hRegular
    obtain ⟨f⟩ := closedIdeal_affineFrame σ V (res g) hSpan hReg
    let E := (Scheme.Modules.overEquiv V.val).fullyFaithfulFunctor
    let h := (Scheme.Modules.overFunctorEquiv V.val).app (ideal σ) ≪≫ f ≪≫
      (Scheme.Modules.restrictUnitIso V.val.ι).symm ≪≫
      ((Scheme.Modules.overFunctorEquiv V.val).app (unit X)).symm
    let i : I := ⟨V, ⟨E.preimageIso h⟩⟩
    exact ⟨V.val, ⟨i, rfl⟩, hxv, hVW⟩
  have hMultiplication (i : I) : IsIso (actualBilinearSectionLeft X (ideal σ) (ideal τ) (ideal δ)
      (μ σ τ δ hProduct) (μr σ τ δ hProduct) (U i) (actualClosedIdealFrameGenerator σ (U i) (e i))) := by
    let W (V : (U i).toScheme.affineOpens) := V.val
    have hW : Set.range W = (U i).toScheme.affineOpens := by
      ext V
      constructor
      · rintro ⟨j, rfl⟩
        exact j.property
      · intro hV
        exact ⟨⟨V, hV⟩, rfl⟩
    have hBasis₀ : Opens.IsBasis (Set.range W) := hW.symm ▸ (U i).toScheme.isBasis_affineOpens
    apply actualBilinearSectionLeft_isIso_of_openRefinement X (ideal σ) (ideal τ) (ideal δ)
      (μ σ τ δ hProduct) (μr σ τ δ hProduct) (U i) (actualClosedIdealFrameGenerator σ (U i) (e i)) W hBasis₀
    intro j
    let V : X.affineOpens := ⟨(U i).ι ''ᵁ W j, j.property.image_of_isOpenImmersion (U i).ι⟩
    let hV : V.val ≤ U i := (U i).ι_image_le (W j)
    exact actualClosedIdealFrameMultiplication_bijective_of_sections σ τ δ hProduct (e i) V hV
      (fun a b => μ σ τ δ hProduct V.val a b)
      (actualClosedIdealProductSections_inclusion σ τ δ hProduct V.val)
  let : IsIso c := actualBilinearSectionCurry_isIso_of_basis X (ideal σ) (ideal τ) (ideal δ) M
    (μ σ τ δ hProduct) (μr σ τ δ hProduct) U hBasis e hMultiplication
  exact asIso c

end WP.Geometry.SectionConormal
