import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedAffineOverlap
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassChartPresentation

/-! The original Z chart detects morphisms of short cubics over nonreduced coefficient rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

private theorem separated_hom_ext_of_chart
    {W X Y S : Scheme.{0}} {f g : X ⟶ Y} (s : Y ⟶ S) [IsSeparated s]
    (h : f ≫ s = g ≫ s) (j : W ⟶ X) [IsSchemeTheoreticallyDominant j]
    (hj : j ≫ f = j ≫ g) : f = g := by
  let X' : Over S := Over.mk (f ≫ s)
  let Y' : Over S := Over.mk s
  let W' : Over S := Over.mk (j ≫ f ≫ s)
  let f' : X' ⟶ Y' := Over.homMk f
  let g' : X' ⟶ Y' := Over.homMk g h.symm
  let j' : W' ⟶ X' := Over.homMk j
  let k := equalizer.ι f' g'
  have hLift : j' ≫ f' = j' ≫ g' := by
    ext1
    change j ≫ f = j ≫ g
    exact hj
  let l := equalizer.lift j' hLift
  have hl : l.left ≫ k.left = j :=
    congrArg (fun u : W' ⟶ X' => u.left) (equalizer.lift_ι j' _)
  have hY : IsSeparated Y'.hom := ‹_›
  have hk : k.left.ker = ⊥ := bot_unique (by
    rw [← j.ker_eq_bot, ← hl]
    exact l.left.le_ker_comp k.left)
  let : IsIso k.left := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hk
  exact (cancel_epi k.left).mp (congrArg (fun u => u.left) (equalizer.condition f' g'))

private theorem specMap_schemeTheoreticallyDominant {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) :
    IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom f)) := by
  let v := Spec.map (CommRingCat.ofHom f)
  have hv : Function.Injective v.appTop.hom := by
    intro a b hab
    apply (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.injective
    apply hf
    have hNat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f)
    exact (congrArg (fun m => m a) hNat).symm.trans
      ((congrArg (fun x => (Scheme.ΓSpecIso (CommRingCat.of S)).hom x) hab).trans
        (congrArg (fun m => m b) hNat))
  refine ⟨?_⟩
  change v.ker = ⊥
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
  exact (RingHom.injective_iff_ker_eq_bot _).mp hv

variable (R : Type) [CommRing R] (A B : R)

/-- The original normalized Z coordinate is regular in the monic Y chart. -/
theorem shortCubic_markChart_Z_regular :
    chartCoordinate R A B 1 2 ∈ nonZeroDivisors (chartRing R A B 1) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro a ha
  rcases subsingleton_or_nontrivial R with hR | hR
  · let : Subsingleton R := hR
    have hz : (0 : chartRing R A B 1) = 1 := by
      have h := congrArg (chartGround R A B 1) (Subsingleton.elim (0 : R) 1)
      simpa only [map_zero, map_one] using h
    exact eq_zero_of_zero_eq_one hz a
  let : Nontrivial R := hR
  let e := yChartEquiv R A B
  let b := yChartAlgebra_basis A B
  have h : (Polynomial.X : Polynomial R) • e a = 0 := by
    have h := congrArg e ha
    rw [map_mul, map_zero, yChartEquiv_evaluate_coordinate] at h
    change e a * AdjoinRoot.of (yChartPolynomial A B) Polynomial.X = 0 at h
    rw [Algebra.smul_def, mul_comm]
    exact h
  apply e.injective
  rw [map_zero]
  apply b.repr.injective
  apply Finsupp.ext
  intro i
  have hi := congrArg (fun a₀ => b.repr a₀ i) h
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] at hi
  have hi' : b.repr (e a) i * (Polynomial.X : Polynomial R) ^ 1 = 0 := by
    rw [pow_one, mul_comm]
    exact hi
  simpa only [map_zero, Finsupp.zero_apply] using Polynomial.mul_X_pow_eq_zero hi'

theorem shortCubic_markedOverlap_injective :
    Function.Injective (markIntoAffineOverlap R A B) := by
  let : Algebra (chartRing R A B 1) (markAffineOverlapRing R A B) :=
    (markIntoAffineOverlap R A B).toAlgebra
  have hLocal := Away.isLocalization_mul (variableClass_degree_one R A B 1)
    (variableClass_degree_one R A B 2) (x := markAffineOverlapElement R A B) rfl Nat.one_ne_zero
  simp only [Away.isLocalizationElem, pow_one] at hLocal
  let : IsLocalization.Away (chartCoordinate R A B 1 2) (markAffineOverlapRing R A B) :=
    hLocal
  change Function.Injective (algebraMap (chartRing R A B 1) (markAffineOverlapRing R A B))
  apply IsLocalization.injective (M := Submonoid.powers (chartCoordinate R A B 1 2))
  rintro _ ⟨n, rfl⟩
  exact pow_mem (shortCubic_markChart_Z_regular R A B) n

/-- The Z chart detects actual morphisms over the base, including over nilpotent base rings. -/
theorem shortCubic_hom_ext_of_affineChart {S Y : Scheme.{0}}
    {f g : projectiveCurve R A B ⟶ Y} (p : Y ⟶ S) [IsSeparated p]
    (hBase : f ≫ p = g ≫ p)
    (hZ : intoCurve R A B 2 ≫ f = intoCurve R A B 2 ≫ g) : f = g := by
  let j := Spec.map (CommRingCat.ofHom (markIntoAffineOverlap R A B))
  let k := Spec.map (CommRingCat.ofHom (affineIntoMarkOverlap R A B))
  have hOverlap : j ≫ intoCurve R A B 1 = k ≫ intoCurve R A B 2 := by
    dsimp only [j, k]
    rw [intoCurve, intoCurve, markIntoAffineOverlap, affineIntoMarkOverlap,
      Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]
  let : IsSchemeTheoreticallyDominant j :=
    specMap_schemeTheoreticallyDominant _ (shortCubic_markedOverlap_injective R A B)
  have hY : intoCurve R A B 1 ≫ f = intoCurve R A B 1 ≫ g := by
    apply separated_hom_ext_of_chart p (by simp only [Category.assoc, hBase]) j
    rw [← Category.assoc, hOverlap, Category.assoc, hZ,
      ← Category.assoc, ← hOverlap, Category.assoc]
  let U : Bool → (projectiveCurve R A B).Opens := fun b =>
    if b then chartOpen R A B 2 else chartOpen R A B 1
  have hU : iSup U = ⊤ := by
    simpa [U, iSup_bool_eq, sup_comm] using markAndAffineCharts_cover R A B
  apply ((projectiveCurve R A B).openCoverOfIsOpenCover U hU).hom_ext
  intro b
  cases b
  · let e := Proj.basicOpenIsoSpec (grading R A B) (variableClass R A B 1)
      (variableClass_degree_one R A B 1) Nat.zero_lt_one
    apply (cancel_epi e.inv).mp
    change e.inv ≫ (chartOpen R A B 1).ι ≫ f = e.inv ≫ (chartOpen R A B 1).ι ≫ g
    have he : e.inv ≫ (chartOpen R A B 1).ι = intoCurve R A B 1 := rfl
    simpa only [← Category.assoc, he] using hY
  · let e := Proj.basicOpenIsoSpec (grading R A B) (variableClass R A B 2)
      (variableClass_degree_one R A B 2) Nat.zero_lt_one
    apply (cancel_epi e.inv).mp
    change e.inv ≫ (chartOpen R A B 2).ι ≫ f = e.inv ≫ (chartOpen R A B 2).ι ≫ g
    have he : e.inv ≫ (chartOpen R A B 2).ι = intoCurve R A B 2 := rfl
    simpa only [← Category.assoc, he] using hZ

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
