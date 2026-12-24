import Mathlib.Tactic.FinCases
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionScalarChange
import Papers.WP.Proof.AlgebraicGeometry.ActualGenusOneOriginalShortProjectiveMap
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointOriginalShortAffineReadoutIso
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointOriginalShortMarkedMorphisms
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeShortCubicInfinityChart
import Papers.WP.Proof.AlgebraicGeometry.MarkedStableFamilies

/-! The original relative short pole algebra gives an actual marked projective morphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

open WeierstrassProjective

variable {R : Type} [CommRing R]

private def originalCoefficients {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of R))
    (O : X.Opens) : R →+* Γ(X, O) :=
  (constants q ≫ actualPoleRestrict (show O ≤ (⊤ : X.Opens) from le_top)).hom

private theorem originalCoefficients_eq_affineGroundConstants {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of R)) (O : X.Opens) :
    originalCoefficients q O = (affineGroundConstants q O).hom := by
  have hTop : affineGroundConstants q ⊤ = constants q :=
    congrArg (fun a => (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ a) q.appLE_eq_app
  have h : constants q ≫ actualPoleRestrict (show O ≤ (⊤ : X.Opens) from le_top) =
      affineGroundConstants q O := by
    rw [← hTop]
    exact affineGroundConstants_restrict q le_top
  exact congrArg (fun f : CommRingCat.of R ⟶ Γ(X, O) => f.hom) h

private theorem originalOpenEvaluation_restrict {X : Scheme.{0}} {P U : X.Opens} (h : P ≤ U)
    (jP : Spec (CommRingCat.of R) ⟶ P.toScheme) (jU : Spec (CommRingCat.of R) ⟶ U.toScheme)
    (hj : jP ≫ X.homOfLE h = jU) (s : Γ(X, U)) :
    evaluateOriginalOpenMark R P jP (actualPoleRestrict h s) =
      evaluateOriginalOpenMark R U jU s := by
  have he : actualPoleRestrict h ≫ P.topIso.inv ≫ WP.Geometry.GroundSections.evaluation jP =
      U.topIso.inv ≫ WP.Geometry.GroundSections.evaluation jU := by
    rw [← Category.assoc, ← actualPoleRestrict_appTop, Category.assoc]
    simp only [WP.Geometry.GroundSections.evaluation]
    rw [← Category.assoc (X.homOfLE h).appTop, ← Scheme.Hom.comp_appTop, hj]
  exact congrArg (fun f => f s) he

private theorem originalCoefficients_at_section {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of R))
    (P : X.Opens) (j : Spec (CommRingCat.of R) ⟶ P.toScheme) (h : j ≫ P.ι ≫ q = 𝟙 _)
    (c : R) : evaluateOriginalOpenMark R P j (originalCoefficients q P c) = c := by
  have hSection : actualPoleRestrict (show P ≤ (⊤ : X.Opens) from le_top) ≫ P.topIso.inv =
      P.ι.appTop := by
    rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_inv, ← Functor.map_comp]
    rfl
  have he : (constants q ≫ actualPoleRestrict le_top) ≫ P.topIso.inv ≫
      WP.Geometry.GroundSections.evaluation j = 𝟙 _ := by
    rw [Category.assoc, ← Category.assoc (actualPoleRestrict le_top), hSection,
      ← Category.assoc, constants_naturality]
    exact constants_evaluation (P.ι ≫ q) j h
  exact congrArg (fun f : CommRingCat.of R ⟶ CommRingCat.of R => f c) he

set_option maxHeartbeats 2900000 in
-- The pole numerators and their marked-chart restrictions are sections on the same original opens.
/-- The actual normalized short relation and algebra of the original affine complement determine
a marked morphism from the given stable curve to the genuine short cubic. Its restriction
is an isomorphism from the original punctured curve to the original affine chart. -/
theorem exists_actualOnePointOriginalShortProjectiveMap_of_originalPoles
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1)
    (U V : F.prestable.curve.Opens)
    (hAffineU : IsAffineOpen U) (hAffineV : IsAffineOpen V)
    (hV : (V : Set F.prestable.curve) = (Set.range (F.prestable.marks 0))ᶜ)
    (j : Spec (CommRingCat.of R) ⟶ U.toScheme) (hj : j ≫ U.ι = F.prestable.marks 0)
    (t : Γ(F.prestable.curve, U)) (ht : evaluateOriginalOpenMark R U j t = 0)
    (hReg : t ∈ nonZeroDivisorsRight Γ(F.prestable.curve, U))
    (hBasic : F.prestable.curve.basicOpen t = U ⊓ V)
    (A B : R) (x y : Γ(F.prestable.curve, V)) (a b : Γ(F.prestable.curve, U))
    (hx : actualPoleRestrict (show U ⊓ V ≤ U from inf_le_left) t ^ 2 *
      actualPoleRestrict (show U ⊓ V ≤ V from inf_le_right) x =
        actualPoleRestrict (show U ⊓ V ≤ U from inf_le_left) (1 + t * a))
    (hy : actualPoleRestrict (show U ⊓ V ≤ U from inf_le_left) t ^ 3 *
      actualPoleRestrict (show U ⊓ V ≤ V from inf_le_right) y =
        actualPoleRestrict (show U ⊓ V ≤ U from inf_le_left) (1 + t * b))
    (hEq : y ^ 2 = x ^ 3 + affineGroundConstants F.prestable.projection V A * x +
      affineGroundConstants F.prestable.projection V B)
    (hRead : letI := (affineGroundConstants F.prestable.projection V).hom.toAlgebra
      ∃ e : zChartAlgebra A B ≃ₐ[R] Γ(F.prestable.curve, V),
        ∀ p : Polynomial (Polynomial R), e (AdjoinRoot.mk (zChartPolynomial A B) p) =
          RelativeGenusOne.actualGenusOneCubicEvaluation x y p) :
    ∃ f : F.prestable.curve ⟶ projectiveCurve R A B,
      f ≫ toBase R A B = F.prestable.projection ∧ F.prestable.marks 0 ≫ f = mark R A B ∧
      ∃ E : V.toScheme ≅ (chartOpen R A B 2).toScheme,
        V.ι ≫ f = E.hom ≫ (chartOpen R A B 2).ι := by
  let X := F.prestable.curve
  let q := F.prestable.projection
  let σ := F.prestable.marks (0 : Fin 1)
  have hEq' : y ^ 2 = x ^ 3 + originalCoefficients q V A * x + originalCoefficients q V B := by
    rw [originalCoefficients_eq_affineGroundConstants]
    exact hEq
  have hMarkedBasic (a₀ : Γ(X, U)) : X.basicOpen (1 + t * a₀) ⊔ V = ⊤ :=
    actualOriginalMark_basicOpen_sup_complement R U V j
      (by simpa only [hj] using hV) _ (by simp [ht])
  obtain ⟨P, hPU, u, v, _, hCover, ⟨l, m, hu, hv⟩, hY, hURec, hVRec⟩ :=
    exists_actualRelativeShortCubicInfinityChart q U V hAffineU t hReg hBasic x y a b A B
      (hMarkedBasic a) (hMarkedBasic b) hx hy hEq'
  obtain ⟨f, fY, fZ, hGround, hFY, hFZ, hYG, hZG, hYC, hZC⟩ :=
    exists_actualGenusOneOriginalShortProjectiveMap q A B P V hCover u v x y hY hEq' hURec hVRec
  have hRange : Set.range σ ⊆ Set.range P.ι := by
    rintro _ ⟨z, rfl⟩
    have hz : σ z ∈ P ⊔ V := by
      rw [hCover]
      exact Opens.mem_top _
    rcases hz with hz | hz
    · exact ⟨⟨σ z, hz⟩, rfl⟩
    · exact False.elim ((hV ▸ (show σ z ∈ (V : Set X) from hz)) (Set.mem_range_self z))
  let jP := IsOpenImmersion.lift P.ι σ hRange
  have hjP : jP ≫ P.ι = σ := IsOpenImmersion.lift_fac _ _ _
  have hJ : jP ≫ X.homOfLE hPU = j := by
    apply (cancel_mono U.ι).mp
    rw [hj, Category.assoc, Scheme.homOfLE_ι, hjP]
  have hEvalT : evaluateOriginalOpenMark R P jP (actualPoleRestrict hPU t) = 0 :=
    (originalOpenEvaluation_restrict hPU jP j hJ t).trans ht
  have hEvalU : evaluateOriginalOpenMark R P jP u = 0 := by simp [hu, hEvalT]
  have hEvalV : evaluateOriginalOpenMark R P jP v = 0 := by simp [hv, hEvalT]
  have hSection : jP ≫ P.ι ≫ q = 𝟙 _ := by
    rw [← Category.assoc, hjP]
    exact F.prestable.section_eq 0
  have hMark : σ ≫ f = mark R A B := by
    rw [← hjP]
    apply actualOriginalShortProjectiveMorphism_preservesMark R A B P jP f fY hFY
    · intro c
      rw [hYG]
      exact originalCoefficients_at_section q P jP hSection c
    · intro i
      rw [hYC]
      fin_cases i <;> simp [hEvalU, hEvalV]
  let := (affineGroundConstants q V).hom.toAlgebra
  obtain ⟨e, hCoord⟩ := hRead
  have hBase (c : R) : fZ (chartGround R A B 2 c) = algebraMap R Γ(X, V) c :=
    (hZG c).trans (DFunLike.congr_fun (originalCoefficients_eq_affineGroundConstants q V) c)
  obtain ⟨E, hAffineIso⟩ :=
    exists_actualOriginalShortAffineChartIso A B V hAffineV x y fZ e hBase hZC hCoord
  exact ⟨f, hGround, hMark, E, hFZ.trans hAffineIso.symm⟩

end WP.AlgebraicGeometry.MarkedCurves
