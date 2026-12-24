import Papers.WP.Proof.AlgebraicGeometry.ActualValuedEtaleConicTail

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
local notation "P" => projectiveLine K
local notation "k" => Spec (CommRingCat.of K)
local notation "π" => lineStructureMorphism K
local notation "o₀" => projectiveOrigin K

open Cutting Generic AxisChart
namespace EtaleAxis

variable [Algebra ℂ R] {p : S ⟶ Spec (CommRingCat.of R)}
    {s : Spec (CommRingCat.of R) ⟶ S} (F : EtaleAxis p s) (d : R) (φ : R →+* K)
local notation "ρ" => parameter d
local notation "σ" => φ.comp (ρ)
local notation "y" => Spec.map (CommRingCat.ofHom φ)
local notation "M" => F.inc ≫ p
local notation "N" => F.projection d ≫ F.inc ≫ p
local notation "G" => fibreMap (y) (F.projection d) (p := (N)) (r := (M)) rfl
local notation "H" => RelativeP1.polynomialChart ℂ K (σ)
local notation "α" => ConicContraction.conicChange ℂ R (ρ) K φ (σ) rfl

local notation "H₀" => BaseChange.polynomialChart ℂ R (ρ) true
local notation "H₁" => BaseChange.polynomialChart ℂ K (σ) true
local notation "I" => ProjectiveLineInfinity.embedding K

variable [IsSeparated p] (D : Patch F.inc F.away.ι (F.projection d))
local notation "q" => D.down ≫ p
local notation "f" => fibreMap (y) D.down (p := (q)) (r := p) rfl

theorem change_bubble (hd : φ d = 0) :
    ∃ C : Bubble (sectionOver (y) s F.section_eq) (f),
      ∀ (x : R) (w : B ⟶ pullback (F.toConic d) (H₀)),
        w ≫ F.tailCoord d = value x →
        (value (φ x) ≫ I) ≫ C.tail ≫ pullback.fst (q) (y) = y ≫ w ≫ F.tail d D := by
  obtain ⟨E,he⟩ := F.tail_identification d φ hd
  let J := D.over (y) p
  have := openOver (y) F.inc p
  have := openOver (y) F.away.ι p
  have : IsClosedImmersion (sectionOver (y) s F.section_eq) :=
    MorphismProperty.of_isPullback (sectionOver_cart (y) s F.section_eq).flip
      (by
        have : IsClosedImmersion (s ≫ p) := by rw [F.section_eq]; infer_instance
        exact IsClosedImmersion.of_comp _ p)
  have := D.proper F.cover
  have : IsSeparated J.down :=
    MorphismProperty.of_isPullback (fibreMap_pullback (y) D.down rfl).flip inferInstance
  obtain ⟨C,hC⟩ := Bubble.patch J (fun x =>
    (F.cover (pullback.fst p (y) x)).imp (fibreMap_mem_range (y) F.inc rfl x)
      (fibreMap_mem_range (y) F.away.ι rfl x))
    (sectionOver_comp (y) F.inc rfl F.lift_sec F.section_eq F.fac) E
  refine ⟨C,?_⟩
  intro x w hw
  have hi : J.inside ≫ pullback.fst (q) (y) = pullback.fst (N) (y) ≫ D.inside :=
    fibreMap_fst (y) D.inside (by rw [← Category.assoc,← D.inner.w, Category.assoc])
  have h : (w ≫ pullback.fst (F.toConic d) (H₀)) ≫ F.toConic d = value x ≫ H₀ := by
    rw [Category.assoc,pullback.condition, ← Category.assoc, ← hw]
  rw [hC,Category.assoc E.tail, hi, ← Category.assoc E.tail,
    ← Category.assoc (value (φ x) ≫ I), he x _ h, Category.assoc, Category.assoc]

theorem unchanged (hd : φ d ≠ 0) : Unchanged p D.down (y) := by
  have hu : IsUnit (BaseChange.scalarValue ℂ K (σ)) := by
    change IsUnit (φ (parameter d X))
    rw [show parameter d X = d from Polynomial.eval₂_X _ _]
    exact isUnit_iff_ne_zero.mpr hd
  obtain ⟨a, ha⟩ := hu
  have h₁ : Unchanged (RelativeP1.toBase ℂ R (ρ)) (contract d) (y) :=
    original (conic_square (ρ) φ a ha) (line_square (ρ) φ)
  have h₂ : Unchanged (F.mapped d ≫ RelativeP1.toBase ℂ R (ρ)) (F.projection d) (y) :=
    Unchanged.restrict h₁ (IsPullback.of_hasPullback _ _).flip
  rw [F.mapped_ground] at h₂
  intro T t m he
  exact patch D F.cover h₂ t m he

theorem unchanged_fibre (hd : φ d ≠ 0) : IsIso (f) := by
  have := F.unchanged d φ D hd (pullback.fst p (y)) (pullback.snd p (y)) pullback.condition
  rw [← (fibreMap_pullback (y) D.down (r := p) rfl).flip.isoPullback_hom_snd]
  infer_instance

end EtaleAxis

end WP.AlgebraicGeometry.MarkedCurves.SepTree
