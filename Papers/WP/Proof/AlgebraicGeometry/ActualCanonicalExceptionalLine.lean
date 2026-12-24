import Papers.WP.Proof.AlgebraicGeometry.ActualExceptionalLaurentMark
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleExceptionalAttachmentTopology
import Papers.WP.Proof.AlgebraicGeometry.ActualContractionExceptionalRigidity
import Papers.WP.Proof.AlgebraicGeometry.ExceptionalComponentAutomorphismTopology
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleFibreDiscrete

/-! The actual original geometric contraction exhibits the attached exceptional line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K]

private abbrev k₀ := IsLocalRing.closedPoint K
private abbrev P := projectiveLine K
private abbrev π := NonzeroProjectiveLine.lineStructureMorphism K
private abbrev c₀ := contraction (0 : K) 0
private abbrev E₀ := expandedCurve (0 : K) 0
private abbrev N₀ := Spec (CommRingCat.of (OriginalRing (0 : K) 0))
private abbrev t₀ := originalZeroNodePoint K
private abbrev i₀ := exceptionalInclusion K

/-- The same original exceptional line, with its actual two surviving
attachments and its genuine interior rational marking. -/
structure ActualCanonicalExceptionalLine {E X : Scheme.{0}}
    (c : E ⟶ X) (t : Spec (CommRingCat.of K) ⟶ X) (s : Spec (CommRingCat.of K) ⟶ E) where
  j : P (K := K) ⟶ E
  cartesian : IsPullback j π c t
  r : K
  hr : r ≠ 0
  mark : affinePoint K r ≫ j = s
  interiorMark : s k₀ ∈ interior (c ⁻¹' ({t k₀} : Set X))
  zeroAttachment : (affinePoint K 0 ≫ j) k₀ ∈ closure (c ⁻¹' ({t k₀} : Set X)ᶜ)
  infinityAttachment : (infinityPoint K ≫ j) k₀ ∈ closure (c ⁻¹' ({t k₀} : Set X)ᶜ)

/-- The actual line is all of the original contraction's old marked fibre. -/
theorem ActualCanonicalExceptionalLine.range_eq {E X : Scheme.{0}}
    {c : E ⟶ X} {t : Spec (CommRingCat.of K) ⟶ X} {s : Spec (CommRingCat.of K) ⟶ E}
    (L : ActualCanonicalExceptionalLine c t s) : Set.range L.j = c ⁻¹' ({t k₀} : Set X) := by
  have h := congrArg (fun f : P (K := K) ⟶ E => Set.range f) L.cartesian.isoPullback_hom_fst
  rw [← h]
  change Set.range (pullback.fst c t ∘ L.cartesian.isoPullback.hom) = _
  rw [Set.range_comp, Set.range_eq_univ.mpr L.cartesian.isoPullback.hom.surjective,
    Set.image_univ, Scheme.Pullback.range_fst]
  exact congrArg (c ⁻¹' ·) (Set.range_eq_singleton fun x => congrArg t (Subsingleton.elim x k₀))

/-- The actual marked original fibre is irreducible. -/
theorem ActualCanonicalExceptionalLine.irreducible {E X : Scheme.{0}}
    {c : E ⟶ X} {t : Spec (CommRingCat.of K) ⟶ X} {s : Spec (CommRingCat.of K) ⟶ E}
    (L : ActualCanonicalExceptionalLine c t s) : IsIrreducible (c ⁻¹' ({t k₀} : Set X)) := by
  let : IrreducibleSpace (P (K := K)) := ProjectiveLineGeometry.projectiveLine_irreducible K
  rw [← L.range_eq, ← Set.image_univ]
  have hU : IsIrreducible (Set.univ : Set (P (K := K))) := (irreducibleSpace_def _).mp inferInstance
  exact hU.image _ L.j.continuous.continuousOn

/-- The two actual étale field charts identify the original exceptional line,
its attachment closures, and its marked interior with those of the true zero node. -/
theorem actualCanonicalExceptionalLine_of_nodalComparison
    {E X A Q : Scheme.{0}} (c : E ⟶ X) (a : A ⟶ X) (b : A ⟶ N₀ (K := K))
    (j : Q ⟶ E) (d : Q ⟶ E₀ (K := K)) (k : Q ⟶ A)
    [Etale a] [Etale b] [Etale j] [Etale d]
    (hLeft : IsPullback j k c a) (hRight : IsPullback d k c₀ b)
    (w : Spec (CommRingCat.of K) ⟶ Q)
    (t : Spec (CommRingCat.of K) ⟶ X) (hOld : (w ≫ k) ≫ a = t)
    (hNode : (w ≫ k) ≫ b = t₀)
    (hStd : (w ≫ d) ≫ expandedProjection (0 : K) 0 = 𝟙 _)
    (hLaurent : (w ≫ d) k₀ ∈ Set.range (expandedMarkChart (0 : K) 0)) :
    Nonempty (ActualCanonicalExceptionalLine c t (w ≫ j)) := by
  let τ := w ≫ k
  let hStdCart := exceptionalFibre_isPullback K
  let I := hRight.lift i₀ (π ≫ τ) (by rw [Category.assoc, hNode]; exact hStdCart.w)
  have hI₁ : I ≫ d = i₀ := hRight.lift_fst _ _ _
  have hI₂ : I ≫ k = π ≫ τ := hRight.lift_snd _ _ _
  have hTot : IsPullback (I ≫ d) π c₀ (τ ≫ b) := by
    rw [hI₁, hNode]
    exact hStdCart
  have hICart : IsPullback I π k τ := hTot.of_right hI₂ hRight
  have hCart : IsPullback (I ≫ j) π c t := hOld ▸ hICart.paste_horiz hLeft
  obtain ⟨r, hr, hMark⟩ := actualExceptionalLaurentMark_nonzero_coordinate K (w ≫ d) hStd hLaurent
  have hrBase : affinePoint K r ≫ π = 𝟙 _ := by
    change (Spec.map (CommRingCat.ofHom (Polynomial.aeval r : Polynomial K →ₐ[K] K).toRingHom) ≫
      NonzeroProjectiveLine.linePolynomialChart K false) ≫ π = _
    rw [Category.assoc, NonzeroProjectiveLine.linePolynomialChart_ground, ← Spec.map_comp, ← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (Polynomial.aeval r).commutes))
  have hWr : affinePoint K r ≫ I = w := by
    apply hRight.hom_ext
    · rw [Category.assoc, hI₁, ← hMark]
    · rw [Category.assoc, hI₂, ← Category.assoc, hrBase, Category.id_comp]
  have ha : c ∘ j = a ∘ k := funext (fun x => congrArg (fun g : Q ⟶ X => g x) hLeft.w)
  have hb : c₀ ∘ d = b ∘ k := funext (fun x => congrArg (fun g : Q ⟶ N₀ (K := K) => g x) hRight.w)
  have hAw : a (k (w k₀)) = t k₀ := congrArg (fun g : Spec (CommRingCat.of K) ⟶ X => g k₀) hOld
  have hBw : b (k (w k₀)) = t₀ k₀ := congrArg (fun g : Spec (CommRingCat.of K) ⟶ N₀ (K := K) => g k₀) hNode
  have hInterior : (w ≫ j) k₀ ∈ interior (c ⁻¹' ({t k₀} : Set X)) := by
    obtain ⟨x, hx⟩ := hLaurent
    have hNear : expandedMarkChart (0 : K) 0 x ∈ interior (c₀ ⁻¹' ({t₀ k₀} : Set (N₀ (K := K)))) :=
      expandedZeroMarkChart_mem_exceptional_interior K x
    rw [hx, ← hBw] at hNear
    have h := actualEtale_exceptional_mem_interior a b k j d c c₀ ha hb k.continuous j.isOpenMap
      d.continuous (w k₀) (actualEtale_fibre_isDiscrete b _) hNear
    rwa [hAw] at h
  have hAttach (z : Spec (CommRingCat.of K) ⟶ P (K := K))
      (hNear : (z ≫ i₀) k₀ ∈ closure (c₀ ⁻¹' ({t₀ k₀} : Set _)ᶜ)) :
      (z ≫ I ≫ j) k₀ ∈ closure (c ⁻¹' ({t k₀} : Set X)ᶜ) := by
    have hK : k ((z ≫ I) k₀) = k (w k₀) := by
      change (z ≫ I ≫ k) k₀ = _
      rw [hI₂]
      change τ ((z ≫ π) k₀) = τ k₀
      exact congrArg τ (Subsingleton.elim _ _)
    have hd : d ((z ≫ I) k₀) = (z ≫ i₀) k₀ := congrArg
      (fun f : P (K := K) ⟶ E₀ (K := K) => f (z k₀)) hI₁
    rw [← hd, ← hBw, ← hK] at hNear
    have h := actualEtale_attachment_mem_closure a b k j d c c₀ ha hb k.continuous j.continuous
      d.isOpenMap ((z ≫ I) k₀) (actualEtale_fibre_isDiscrete a _) hNear
    rw [hK, hAw] at h
    exact h
  have hEnds := expandedZeroExceptional_attachments_mem_closure K
  exact ⟨{
    j := I ≫ j
    cartesian := hCart
    r := r
    hr := hr
    mark := by rw [← Category.assoc, hWr]
    interiorMark := hInterior
    zeroAttachment := hAttach (affinePoint K 0) hEnds.1
    infinityAttachment := hAttach (infinityPoint K) hEnds.2 }⟩

end WP.AlgebraicGeometry.MarkedCurves
