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

theorem main_ground : C.main ≫ f ≫ p = p := by
  rw [← Category.assoc, C.section_eq,Category.id_comp]

theorem tail_ground (hs : s ≫ p = 𝟙 _) : C.tail ≫ f ≫ p = π := by
  rw [← Category.assoc,C.tail_eq, Category.assoc, hs, Category.comp_id]

theorem line_field (z : k ⟶ Spec (CommRingCat.of ℂ)) : PrestableFieldFibre (π) 0 := by
  let e := complexTrinionGeometricFibreMarkedIso (𝟙 _) K z
  exact prestableFieldFibre_of_iso ((complexTrinionPrestableFamily (𝟙 _)).geometricFibres K z)
    e.symm.iso e.symm.hom_over

include C in
theorem attach [IsReduced T] (z : k ⟶ Spec (CommRingCat.of ℂ))
    {r : T ⟶ k} [IsProper r] (he : f ≫ p = r)
    (hp : PrestableFieldFibre p g) (hs : s ≫ p = 𝟙 _)
    (sm : SmoothSectionNeighbourhood p s) : PrestableFieldFibre r g := by
  let hn : SmoothSectionNeighbourhood (π) o₀ := {
    U := _
    j := 𝟙 _
    sectionLift := o₀
    factor := Category.comp_id _
    smooth := by rw [Category.id_comp]; exact originalProjectiveLine_smooth _ }
  exact Clutch.fibre p (π) r s o₀ hs origin_ground sm hn C.main C.tail
    (by rw [← he,C.main_ground]) (by rw [← he,C.tail_ground hs])
    C.meet C.cover hp (line_field z)

end Bubble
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

variable [IsProper p] (D : Patch F.inc F.away.ι (F.projection d))
local notation "q" => D.down ≫ p
local notation "f" => fibreMap (y) D.down (p := (q)) (r := p) rfl

variable [LocallyOfFinitePresentation p]

theorem fibre {g : ℕ} (hp : ∀ (L : Type) [Field L] (u : Spec (CommRingCat.of L) ⟶ B),
    PrestableFieldFibre (pullback.snd p u) g)
    (sm : ∀ (L : Type) [Field L] (u : Spec (CommRingCat.of L) ⟶ B),
      SmoothSectionNeighbourhood (pullback.snd p u) (sectionOver u s F.section_eq))
    (t : k ⟶ B) : PrestableFieldFibre (pullback.snd (q) t) g := by
  obtain ⟨a,rfl⟩ := Spec.map_surjective t
  let ψ : R →+* K := a.hom
  by_cases hd : ψ d = 0
  · have := atWorstNodal_isReduced _ (F.nodal d D (fun L _ u => (hp L u).nodal) K (Spec.map a))
    have := D.proper F.cover
    obtain ⟨E,_⟩ := F.change_bubble d ψ D hd
    exact E.attach (Spec.map a ≫ Spec.algebraMap ℂ R)
      (fibreMap_snd (Spec.map a) D.down rfl) (hp K _) (sectionOver_snd _ _ _) (sm K _)
  have := F.unchanged_fibre d ψ D hd
  exact prestableFieldFibre_of_iso (hp K _) (asIso (fibreMap (Spec.map a) D.down (r := p) rfl))
    (fibreMap_snd _ D.down rfl)

end EtaleAxis

end WP.AlgebraicGeometry.MarkedCurves.SepTree
