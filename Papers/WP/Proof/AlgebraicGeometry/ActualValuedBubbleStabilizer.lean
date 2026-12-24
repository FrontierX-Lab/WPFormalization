import Papers.WP.Proof.AlgebraicGeometry.ActualValuedEtaleConicFlat

/-! Transport of a rational tail through a neighbourhood of its centre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {R : Type} [CommRing R] {S T U V W Y Z : Scheme.{0}}
local notation "B" => Spec (CommRingCat.of R)
local notation "A" => Spec (CommRingCat.of (Polynomial R))
open NonzeroProjectiveLine ProjectiveNodeComponents ProjectiveLineSpecialPoints
open ProjectiveComponentSpecialPoints NodeIntersection ComponentStability
open WP.AlgebraicGeometry.NodalH1
open scoped WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine

open scoped WP.Geometry.GeneralFieldFibre

variable {K : Type} [Field K] {X' Y' Z' : Scheme.{0}}
local notation "k" => Spec (CommRingCat.of K)
local notation "π" => lineStructureMorphism K
local notation "o₀" => projectiveOrigin K

open Cutting Generic AxisChart WP.Geometry.Prestable
namespace Bubble


variable {g n m : ℕ} {p : S ⟶ Spec (CommRingCat.of K)}
    {s : Spec (CommRingCat.of K) ⟶ S} {f : T ⟶ S} (C : Bubble s f)


local notation "I" => ProjectiveLineInfinity.embedding K

/-- Extra markings along an isomorphism may only decrease the stabilizer. -/
theorem finite_refine {r : T ⟶ k} {a : Fin n → (k ⟶ S)} {c : Fin m → (k ⟶ T)}
    (e : T ≅ S) (he : e.hom ≫ p = r) (h : ∀ i, ∃ j, c j ≫ e.hom = a i)
    [Finite (MarkedFamilyIso p p a a)] : Finite (MarkedFamilyIso r r c c) := by
  let L : MarkedFamilyIso r r c c → MarkedFamilyIso p p a a := fun b => {
    iso := e.symm.trans (b.iso.trans e)
    hom_over := by
      change (e.inv ≫ b.iso.hom ≫ e.hom) ≫ p = p
      rw [Category.assoc, Category.assoc, he, b.hom_over, ← he, Iso.inv_hom_id_assoc]
    marks := by
      intro i
      obtain ⟨j,hj⟩ := h i
      change a i ≫ e.inv ≫ b.iso.hom ≫ e.hom = a i
      rw [← hj, Category.assoc,Iso.hom_inv_id_assoc,← Category.assoc, b.marks] }
  refine Finite.of_injective L ?_
  intro b d hb
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  have hw := congrArg (fun z : MarkedFamilyIso p p a a => z.iso.hom) hb
  exact (cancel_mono e.hom).mp ((cancel_epi e.inv).mp hw)

def three : Fin 3 → (k ⟶ projectiveLine K) :=
  ![value (0 : K) ≫ I, value (1 : K) ≫ I, o₀]

theorem three_ground (i : Fin 3) : three i ≫ π = 𝟙 _ := by
  fin_cases i
  · exact EtaleAxis.infinity_sec _
  · exact EtaleAxis.infinity_sec _
  exact origin_ground

theorem coordinate_one (σ : ℂ[X] →+* K) : value (1 : K) ≫ I = affinePoint K 1 := by
  have h : value (1 : K) ≫ RelativeP1.polynomialChart ℂ K σ true =
      value (1 : K) ≫ RelativeP1.polynomialChart ℂ K σ false :=
    ConicContraction.value_one ℂ K σ
  have hh := absolute_points («I» := Unit) σ (fun _ => 1) (some ())
  change (value (1 : K) ≫ RelativeP1.polynomialChart ℂ K σ false) ≫
    (absolute σ).hom = affinePoint K 1 at hh
  rw [← h, Category.assoc,absolute_chart] at hh
  exact hh

theorem coordinate_zero (σ : ℂ[X] →+* K) : value (0 : K) ≫ I = infinityPoint K := by
  have hh := absolute_points («I» := Unit) σ (fun _ => 1) none
  change (value (0 : K) ≫ RelativeP1.polynomialChart ℂ K σ true) ≫
    (absolute σ).hom = infinityPoint K at hh
  rw [Category.assoc,absolute_chart] at hh
  exact hh

theorem finite_three [IsAlgClosed K] (z : k ⟶ Spec (CommRingCat.of ℂ)) :
    Finite (MarkedFamilyIso (π) (π) three three) := by
  let e := complexTrinionGeometricFibreMarkedIso (𝟙 _) K z
  let D := complexTrinionPrestableFamily (𝟙 (Spec (CommRingCat.of ℂ)))
  let u := pullback.snd D.projection z
  let : Finite (MarkedFamilyIso u u (fibreMarks D z) (fibreMarks D z)) :=
    (complexTrinionStableFamily (𝟙 _)).stable K z
  obtain ⟨φ,-⟩ := Spec.map_surjective z
  let σ := φ.hom.comp (Polynomial.evalRingHom (0 : ℂ))
  apply finite_refine (a := fibreMarks D z)
    e.symm.iso e.symm.hom_over
  intro i
  rw [← e.symm.marks i]
  suffices ∃ j, three j = complexTrinionProjectiveMarks K i by
    obtain ⟨j,hj⟩ := this
    exact ⟨j, by rw [hj]⟩
  fin_cases i
  · exact ⟨2,(affineZero_eq_origin K).symm⟩
  · exact ⟨0,coordinate_zero σ⟩
  exact ⟨1,coordinate_one σ⟩

end Bubble

end WP.AlgebraicGeometry.MarkedCurves.SepTree
