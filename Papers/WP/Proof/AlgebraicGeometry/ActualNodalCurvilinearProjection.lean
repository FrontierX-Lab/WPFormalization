import Papers.WP.Proof.AlgebraicGeometry.ActualNodalProjectionSingularFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothRationalStalkPrincipal

/-! A genuine finite flat projection of the original nodal curve can be
chosen so that every actual closed-point fibre stalk is curvilinear. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.GroundSections WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}}

/-- The union of actual opens on which the original curve is smooth of
relative dimension one. -/
def actualSmoothLineLocus (q : X ⟶ Spec (CommRingCat.of K)) : X.Opens :=
  sSup {U : X.Opens | SmoothOfRelativeDimension 1 (U.ι ≫ q)}

/-- The original smooth-line predicate is membership in its actual open locus. -/
theorem actualSmoothLineLocus_mem_iff (q : X ⟶ Spec (CommRingCat.of K)) (x : X) :
    x ∈ actualSmoothLineLocus q ↔ SmoothAt q x := by
  constructor
  · intro hx
    obtain ⟨U, hU, hxU⟩ := Opens.mem_sSup.mp hx
    let V : X.Opens := U
    exact ⟨V.toScheme, V.ι, inferInstance, ⟨x, hxU⟩, rfl, hU⟩
  · rintro ⟨P, j, hj, y, rfl, hs⟩
    let := hj
    let U := j.opensRange
    let e := j.isoOpensRange
    have he : e.inv ≫ j = U.ι := (Iso.inv_comp_eq e).mpr (Scheme.Hom.isoOpensRange_hom_ι j).symm
    have hU : SmoothOfRelativeDimension 1 (U.ι ≫ q) := by
      rw [← he, Category.assoc]
      exact HasRingHomProperty.comp_of_isOpenImmersion (P := @SmoothOfRelativeDimension 1)
        e.inv (j ≫ q) hs
    exact Opens.mem_sSup.mpr ⟨U, hU, ⟨y, rfl⟩⟩

set_option maxHeartbeats 2800000 in
-- The actual generic open, singular affine jets, and true fibre stalks are used together.
/-- The original proper nodal curve has a finite flat projective-line
projection for which every original closed point has a curvilinear
scheme-theoretic fibre stalk. -/
theorem exists_actualNodalFiniteFlatProjection_curvilinearClosedFibres
    [IsAlgClosed K] [IsReduced X] {genus : ℕ}
    (q : X ⟶ Spec (CommRingCat.of K)) (F : PrestableFieldFibre q genus) :
    ∃ E : X ⟶ projectiveLine K, E ≫ lineStructureMorphism K = q ∧ IsFinite E ∧ Flat E ∧
      ∀ x : X, IsClosed ({x} : Set X) →
        (maximalIdeal ((E.fiber (E x)).presheaf.stalk (E.asFiber x))).IsPrincipal := by
  classical
  let : IsProper q := F.proper
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let G := actualSmoothLineLocus q
  let J := {x : X // x ∉ G}
  have hGeneric (Z : Set X) (hZ : Z ∈ irreducibleComponents X) : hZ.1.genericPoint ∈ G :=
    (actualSmoothLineLocus_mem_iff q _).mpr <|
      actualNodal_componentGenericPoint_smoothAt q F.nodal hZ
        (hZ.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z hZ))
  obtain ⟨V, hV, hJ, ε, hKer, hProjection⟩ :=
    exists_actualNodalFiniteFlatProjection_allJetsOutsideGenericOpen q F G hGeneric
  let : Algebra K Γ(X, V) := actualOpenGroundAlgebra q V
  have hParameters (j : J) : ∃ u v : X.presheaf.stalk j.val,
      maximalIdeal (X.presheaf.stalk j.val) = Ideal.span {u, v} := by
    rcases F.nodal j.val with hSmooth | hNode
    · exact (j.property ((actualSmoothLineLocus_mem_iff q j.val).mpr hSmooth)).elim
    · obtain ⟨c⟩ := hNode
      exact actualNodeNeighbourhood_stalkParameters c
  choose u v hPair using hParameters
  have hu (j : J) : u j ∈ maximalIdeal (X.presheaf.stalk j.val) :=
    (hPair j).symm ▸ Ideal.subset_span (by simp)
  choose a hVan hJet using fun j : J =>
    actualAffineGerm_realizesFirstOrderJet q V hV j.val (hJ j) (ε j) (hKer j) (u j) (hu j)
  obtain ⟨E, β, hE, hFinite, hFlat, hEV, hChart, hBeta⟩ := hProjection (fun _ => 2) a
  refine ⟨E, hE, hFinite, hFlat, fun x hx => ?_⟩
  by_cases hs : x ∈ G
  · exact actualProjectionSmoothAtFibre_maximalIdeal_isPrincipal E q x hx
      ((actualSmoothLineLocus_mem_iff q x).mp hs)
  · let j : J := ⟨x, hs⟩
    exact actualProjectionSingularFibre_maximalIdeal_principal q E V β hEV hChart x (hJ j) (v j)
      (actualLocalParameters_replaceModuloSquare (u j) (v j) _ (hPair j) (hJet j β (hBeta j)))

end WP.AlgebraicGeometry.MarkedCurves
