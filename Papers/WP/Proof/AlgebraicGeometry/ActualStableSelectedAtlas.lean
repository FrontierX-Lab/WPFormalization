import Papers.WP.Proof.AlgebraicGeometry.ActualStableSelectedChartTest
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRepresentativeChartAtlas

/-! Iterating the relative smooth locus minus the sections gives actual
étale charts over the locus where the retained ordered sections are stable. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.SelectedChart

open StableMarkedFamilyOver NodalFreshMark

private abbrev U := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver U g n

variable {g n m : ℕ} {ι : Type}

section Finite

variable {T : Scheme.{0}} (i : Fin m ↪ Fin n)

/-- A larger collection of markings still makes the same family stable. -/
theorem stable_last (D : StableMarkedCurveFamily T g (n + 1))
    (h : StaysStable (i.trans Fin.castSuccEmb) D) : StaysStable Fin.castSuccEmb D := by
  intro K _ _ y
  let q := pullback.snd D.prestable.projection y
  let s := fibreMarks (actualPrestableSelectedMarks Fin.castSuccEmb D) y
  let t := fibreMarks (actualPrestableSelectedMarks (i.trans Fin.castSuccEmb) D) y
  let f : MarkedFamilyIso q q s s → MarkedFamilyIso q q t t := fun a =>
    ⟨a.iso,a.hom_over,fun j => a.marks (i j)⟩
  let : Finite (MarkedFamilyIso q q t t) := h K y
  exact Finite.of_injective f (fun _ _ he => MarkedFamilyIso.ext_iso
    (congrArg (fun z : MarkedFamilyIso q q t t => z.iso) he))

/-- The new parameter still has the prescribed stable subfamily of markings. -/
theorem stable_family (F : StableMarkedCurveFamily T g n) (h : StaysStable i F) :
    StaysStable (i.trans Fin.castSuccEmb) (family F) := by
  intro K _ _ y
  let f := base F
  let D := cartesianStableFamily F f
  let q := pullback.snd D.prestable.projection y
  let s := fibreMarks (actualPrestableSelectedMarks (i.trans Fin.castSuccEmb) (family F)) y
  let t := fibreMarks (actualPrestableSelectedMarks i D) y
  have hmark (j : Fin n) : (family F).prestable.marks j.castSucc = D.prestable.marks j := by
    apply pullback.hom_ext
    · exact (old_mark F j).trans
        (cartesianMarks_fst F.prestable.projection f F.prestable.marks
          F.prestable.section_eq j).symm
    · exact ((family F).prestable.section_eq j.castSucc).trans (D.prestable.section_eq j).symm
  have he (j : Fin m) : s j = t j := by
    apply pullback.hom_ext
    · change pullback.lift _ _ _ ≫ pullback.fst D.prestable.projection y =
        pullback.lift _ _ _ ≫ pullback.fst D.prestable.projection y
      rw [pullback.lift_fst,pullback.lift_fst]
      exact congrArg (y ≫ ·) (hmark (i j))
    · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
  have ht : Finite (MarkedFamilyIso q q t t) := pull i F h f K y
  change Finite (MarkedFamilyIso q q s s)
  rw [funext he]
  exact ht

end Finite

/-- Charts locally of finite presentation, with jointly surjective étale
comparisons on all locally Noetherian tests satisfying the selected stability condition. -/
structure Atlas (i : Fin m ↪ Fin n) (Y : ι → M g n) : Prop where
  presented : ∀ k, LocallyOfFinitePresentation (Y k).ground
  stable : ∀ k, StaysStable i (Y k).family
  cover : ∀ (X : M g n), StaysStable i X.family →
    ∃ (P : ι → Scheme.{0})
      (C : ∀ k, MarkedChartSpan X.ground (Y k).ground X.family (Y k).family (P k)),
      (∀ k, (C k).Universal) ∧ (∀ k, Etale (C k).left) ∧
        ∀ x : X.base, ∃ (k : ι) (z : P k), (C k).left z = x

/-- One more point on the original, possibly nodal family, outside the old sections. -/
def extend (X : M g n) : M g (n + 1) where
  base := parameter X.family
  noetherian := by
    have := X.family.prestable.lfp
    have : IsOpenImmersion (point X.family) := inferInstance
    exact LocallyOfFiniteType.isLocallyNoetherian (base X.family)
  ground := base X.family ≫ X.ground
  family := family X.family

variable (Y : ι → M g n)

/-- When no section is deleted the condition is automatic. -/
theorem start [∀ k, LocallyOfFinitePresentation (Y k).ground] (h : chartAtlas Y) :
    Atlas (Function.Embedding.refl _) Y := by
  refine ⟨fun _ => inferInstance,?_,fun X _ => h X⟩
  intro k K _ _ y
  exact (Y k).family.stable K y

/-- The representing comparison schemes are unchanged by insertion of a free mark. -/
theorem succ (i : Fin m ↪ Fin n) (h : Atlas i Y) :
    Atlas (i.trans Fin.castSuccEmb) (fun k => extend (Y k)) := by
  refine ⟨?_,fun k => stable_family i _ (h.stable k),?_⟩
  · intro k
    have := h.presented k
    have := (Y k).family.prestable.lfp
    have : IsOpenImmersion (point (Y k).family) := inferInstance
    change LocallyOfFinitePresentation
      ((point (Y k).family ≫ (Y k).family.prestable.projection) ≫ (Y k).ground)
    infer_instance
  intro X hX
  let B := actualStableSelectedMarks Fin.castSuccEmb X.family (stable_last i X.family hX)
  let R : M g n := ⟨X.base,X.noetherian,X.ground,B⟩
  have hR : StaysStable i R.family := by
    intro K _ _ y
    exact hX K y
  obtain ⟨P,C,hc,he,hs⟩ := h.cover R hR
  exact ⟨P,fun k => MarkedChartSpan.Nodal.withExtra X.family (Y k).family B.stable (C k),
    fun k => MarkedChartSpan.Nodal.universal_withExtra X.family (Y k).family
      B.stable (C k) (hc k),he,hs⟩

/-- Any number of free ordered points may be appended to a chart atlas. -/
theorem iterate [∀ k, LocallyOfFinitePresentation (Y k).ground]
    (h : chartAtlas Y) (hn : n ≤ m) :
    ∃ Z : ι → M g m, Atlas (Fin.castLEEmb hn) Z := by
  induction m, hn using Nat.le_induction with
  | base => exact ⟨Y,start Y h⟩
  | succ m hm ih =>
    obtain ⟨Z,hZ⟩ := ih
    exact ⟨_,succ Z _ hZ⟩

/-- Start with the universal stable curve over each unmarked chart. Its
first retained point is unrestricted, even at the nodes of the original curve. -/
theorem from_unmarked (h : 2 < 2 * g) (Y : ι → M g 0)
    [∀ k, LocallyOfFinitePresentation (Y k).ground] (hy : chartAtlas Y)
    (hn : 1 ≤ n) :
    ∃ Z : ι → M g n, Atlas (Fin.castLEEmb hn) Z := by
  let Z := fun k => (forgetPointRepresentativeFunctor h).obj (Y k)
  have (k : ι) : LocallyOfFinitePresentation (Z k).ground := by
    have := (Y k).family.prestable.lfp
    change LocallyOfFinitePresentation ((Y k).family.prestable.projection ≫ (Y k).ground)
    infer_instance
  exact iterate Z (chartAtlas_forgetPointRepresentative h Y hy) hn

end WP.AlgebraicGeometry.MarkedCurves.SelectedChart
