import Papers.WP.Proof.AlgebraicGeometry.ActualStableComplexLogarithmicProj
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicClosedFibreVanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualPositivePowerPencilNeighbourhood
import Papers.WP.Proof.AlgebraicGeometry.ActualPositivePowerPencilCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineReciprocalFinitePencil

/-! A finite relative line map on a principal neighbourhood of each ground point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.RelativeP1 WP.Geometry.Prestable
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

section Pencil

variable {R : Type} [CommRing R] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of R))
    [IsProper q] {ι : Type} (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))
    {d : ℕ} (s t : actualZariskiLinePowerSections O u d)

local notation "W" => actualZariskiLinePowerSections_nonvanishing O u

private theorem finiteOfPencil (hu : ∀ i j, IsUnit (u i j))
    (hs : IsAffineOpen (W s)) (ht : IsAffineOpen (W t)) (h : W s ⊔ W t = ⊤)
    (ρ : Polynomial ℂ →+* R) :
    ∃ E : X ⟶ Line ℂ R ρ, IsFinite E ∧ E ≫ toBase ℂ R ρ = q ∧
      E ⁻¹ᵁ (polynomialChart ℂ R ρ false).opensRange = W s ∧
      E ⁻¹ᵁ (polynomialChart ℂ R ρ true).opensRange = W t := by
  let c := actualPositivePowerPencilCoordinate O u (d := d)
  exact exists_actualAffineReciprocalFinitePencil ℂ ρ q (W s) (W t)
    (c s t) (c t s) hs ht h (actualPositivePowerPencilCoordinate_basicOpen O u hu s t)
    (actualPositivePowerPencilCoordinate_basicOpen O u hu t s)
    (actualPositivePowerPencilCoordinate_reciprocal O u hu s t)

private theorem finiteOnPrincipal (hu : ∀ i j, IsUnit (u i j))
    (hs : IsAffineOpen (W s)) (ht : IsAffineOpen (W t))
    (r : R) (h : q ⁻¹ᵁ PrimeSpectrum.basicOpen r ≤ W s ⊔ W t)
    (ρ : Polynomial ℂ →+* Localization.Away r) :
    let b := Spec.algebraMap R (Localization.Away r)
    ∃ E : pullback q b ⟶ Line ℂ (Localization.Away r) ρ,
      IsFinite E ∧ E ≫ toBase ℂ (Localization.Away r) ρ = pullback.snd q b ∧
      E ⁻¹ᵁ (polynomialChart ℂ (Localization.Away r) ρ false).opensRange =
        pullback.fst q b ⁻¹ᵁ W s ∧
      E ⁻¹ᵁ (polynomialChart ℂ (Localization.Away r) ρ true).opensRange =
        pullback.fst q b ⁻¹ᵁ W t := by
  intro b
  let f := pullback.fst q b
  let p := pullback.snd q b
  let : IsProper p := inferInstanceAs (IsProper (pullback.snd q b))
  let : IsAffineHom f := MorphismProperty.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback q b).flip inferInstance
  let P := fun i => f ⁻¹ᵁ O i
  let w := actualZariskiGluedLine_restrictTransition O u f
  let a := actualZariskiLinePowerSections_pullback O u f d
  have hw (i j : ι) : IsUnit (w i j) := (hu i j).map (f.app (O i ⊓ O j)).hom
  have eq (v : actualZariskiLinePowerSections O u d) :
      actualZariskiLinePowerSections_nonvanishing P w (a v) = f ⁻¹ᵁ W v :=
    actualZariskiLinePowerSections_nonvanishing_pullback O u f v
  rw [← eq s, ← eq t]
  refine finiteOfPencil p P w (a s) (a t) hw ?_ ?_ ?_ ρ
  · rw [eq]
    exact hs.preimage f
  · rw [eq]
    exact ht.preimage f
  · rw [eq, eq]
    apply top_unique
    intro x _
    have hq : q (f x) = b (p x) := congrArg
      (fun g : pullback q b ⟶ Spec (CommRingCat.of R) => g x) pullback.condition
    have hr : q (f x) ∈ b.opensRange := ⟨p x, hq.symm⟩
    rw [show b.opensRange = PrimeSpectrum.basicOpen r from
      Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of R) r] at hr
    exact h (show f x ∈ q ⁻¹ᵁ PrimeSpectrum.basicOpen r from hr)

end Pencil

private abbrev chartOpens {R : Type} [CommRing R] {g n : ℕ}
    {G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    (B : ActualStableLogarithmicFiniteFramesArbitraryBase G) (i : Fin B.size) := (B.opens i).val

private abbrev chartTransition {R : Type} [CommRing R] {g n : ℕ}
    {G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    (B : ActualStableLogarithmicFiniteFramesArbitraryBase G) (i j : Fin B.size) :
    Γ(G.prestable.curve, chartOpens B i ⊓ chartOpens B j) :=
  actualOpenFrameTransition (chartOpens B) B.frame i j

variable {R : Type} [CommRing R] [Algebra ℂ R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

set_option maxHeartbeats 1500000 in
-- The original fibre and the principal localization use the same two global sections.
/-- A genuine principal localization at the chosen point suffices for a finite line map.
The original curve is restricted along the localization, with its projection preserved. -/
theorem exists_actualStableComplexPrincipalFiniteProjection (hRange : 2 < 2 * g + n)
    (z : Spec (CommRingCat.of R)) :
    ∃ r : R, r ∉ z.asIdeal ∧
      let b := Spec.algebraMap R (Localization.Away r)
      ∃ (ρ : Polynomial ℂ →+* Localization.Away r)
        (E : pullback F.prestable.projection b ⟶ Line ℂ (Localization.Away r) ρ),
        IsFinite E ∧ E ≫ toBase ℂ (Localization.Away r) ρ =
          pullback.snd F.prestable.projection b ∧
        ∃ (B : ActualStableLogarithmicFiniteFramesArbitraryBase (cartesianStableFamily F b))
          (d : ℕ) (_ : 0 < d)
          (s t : actualZariskiLinePowerSections (chartOpens B) (chartTransition B) d),
          E ⁻¹ᵁ (polynomialChart ℂ (Localization.Away r) ρ false).opensRange =
            actualZariskiLinePowerSections_nonvanishing (chartOpens B) (chartTransition B) s ∧
          E ⁻¹ᵁ (polynomialChart ℂ (Localization.Away r) ρ true).opensRange =
            actualZariskiLinePowerSections_nonvanishing (chartOpens B) (chartTransition B) t := by
  let A := actualStableLogarithmicFiniteFrames_arbitraryBase F
  let O := fun i => (A.opens i).val
  let u : ∀ i j, Γ(F.prestable.curve, O i ⊓ O j) :=
    fun i j => actualOpenFrameTransition O A.frame i j
  let q := F.prestable.projection
  let : IsProper q := F.prestable.proper
  let : F.prestable.curve.IsSeparated := ⟨by rw [← terminal.comp_from q]; infer_instance⟩
  let p := q.fiberToSpecResidueField z
  let : IsProper p :=
    (F.prestable.geometricFibres _ ((Spec (CommRingCat.of R)).fromSpecResidueField z)).proper
  let : IsLocallyNoetherian (q.fiber z) := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace ↥(q.fiber z) := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian (q.fiber z) := ⟨⟩
  have hn : AtWorstNodal p :=
    (F.prestable.geometricFibres _ ((Spec (CommRingCat.of R)).fromSpecResidueField z)).nodal
  have ha (i) : IsAffineOpen ((⊤ : F.prestable.curve.Opens) ⊓ O i) := by
    rw [top_inf_eq]
    exact (A.opens i).property
  have hj (i j) : IsAffineOpen ((⊤ : F.prestable.curve.Opens) ⊓ (O i ⊓ O j)) := by
    rw [top_inf_eq]
    exact (A.opens i).property.inf (A.opens j).property
  have hu (i j) : IsUnit (u i j) := (actualOpenFrameTransition O A.frame i j).isUnit
  obtain ⟨r, hr, d, hd, s, t, hs, ht, h⟩ := exists_actualPositivePowerPencilNeighbourhood
    q z O u ha hj hu (algebraMap ℂ R) hn
      (actualStableComplexLogarithmicProj_affinePositiveCover F A hRange)
  let φ := (algebraMap R (Localization.Away r)).comp
    (algebraMap ℂ R)
  let ρ := φ.comp (Polynomial.evalRingHom (0 : ℂ))
  obtain ⟨E, he, hq, hc, hv⟩ := finiteOnPrincipal q O u s t hu hs ht r h ρ
  let b := Spec.algebraMap R (Localization.Away r)
  let B := actualStableLogarithmicFramesOfBaseChange F A b
  let f := pullback.fst q b
  refine ⟨r, hr, ρ, E, he, hq, B, d, hd, ?_⟩
  have ht' : chartTransition B = actualZariskiGluedLine_restrictTransition O u f :=
    actualStableLogarithmicFramesOfBaseChange_transition F A b
  rw [ht']
  exact ⟨actualZariskiLinePowerSections_pullback O u f d s,
    actualZariskiLinePowerSections_pullback O u f d t,
    hc.trans (actualZariskiLinePowerSections_nonvanishing_pullback O u f s).symm,
    hv.trans (actualZariskiLinePowerSections_nonvanishing_pullback O u f t).symm⟩

end WP.AlgebraicGeometry.MarkedCurves
