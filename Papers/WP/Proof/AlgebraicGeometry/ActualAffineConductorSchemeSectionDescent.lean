import Papers.WP.Proof.AlgebraicGeometry.ActualAffineConductorFiniteEtaleDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionScalarChange
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! The actual global sections of an affine scheme conductor diagram
satisfy the exact ring pullback if they do on its genuine affine flat
charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {A : Type} [CommRing A]

private abbrev S := Spec (CommRingCat.of A)
private abbrev coefficient {Y : Scheme.{0}} (p : Y ⟶ S (A := A)) := affineGroundConstants p ⊤

private theorem coefficient_eq_top {Y : Scheme.{0}} (p : Y ⟶ S (A := A)) :
    coefficient p = affineGroundConstantsTop p :=
  congrArg ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ ·) p.appLE_eq_app

private theorem coefficient_appTop {Y Z : Scheme.{0}}
    (p : Y ⟶ S (A := A)) (q : Z ⟶ S (A := A)) (v : Y ⟶ Z) (h : v ≫ q = p) :
    coefficient q ≫ v.appTop = coefficient p := by
  rw [coefficient_eq_top, coefficient_eq_top]
  unfold affineGroundConstantsTop
  rw [Category.assoc]
  exact congrArg ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ ·)
    ((Scheme.Hom.comp_app v q ⊤).symm.trans (congrArg (·.appTop) h))

/-- The exact map of global sections over the prescribed original
affine ground. -/
def actualAffineConductorSectionAlgHom {Y Z : Scheme.{0}}
    (p : Y ⟶ S (A := A)) (q : Z ⟶ S (A := A)) (v : Y ⟶ Z) (h : v ≫ q = p) :
    let _ : Algebra A Γ(Y, ⊤) := (coefficient p).hom.toAlgebra
    let _ : Algebra A Γ(Z, ⊤) := (coefficient q).hom.toAlgebra
    Γ(Z, ⊤) →ₐ[A] Γ(Y, ⊤) := by
  let _ : Algebra A Γ(Y, ⊤) := (coefficient p).hom.toAlgebra
  let _ : Algebra A Γ(Z, ⊤) := (coefficient q).hom.toAlgebra
  refine { toRingHom := v.appTop.hom, commutes' := fun t ↦ ?_ }
  exact ConcreteCategory.congr_hom (coefficient_appTop p q v h) t

variable (T : Type) [CommRing T] [Algebra A T]

private abbrev chart := Spec.map (CommRingCat.ofHom (algebraMap A T))
private abbrev chartOf {Y : Scheme.{0}} (p : Y ⟶ S (A := A)) := pullback p (chart T)

/-- The literal map between the two actual base changed affine schemes
over the same prescribed affine chart. -/
def actualAffineConductorChartMap {Y Z : Scheme.{0}}
    (p : Y ⟶ S (A := A)) (q : Z ⟶ S (A := A)) (v : Y ⟶ Z) (h : v ≫ q = p) :
    chartOf T p ⟶ chartOf T q :=
  pullback.lift (pullback.fst p (chart T) ≫ v) (pullback.snd p (chart T))
    (by rw [Category.assoc, h, pullback.condition])

@[reassoc] private theorem chartMap_fst {Y Z : Scheme.{0}}
    (p : Y ⟶ S (A := A)) (q : Z ⟶ S (A := A)) (v : Y ⟶ Z) (h : v ≫ q = p) :
    actualAffineConductorChartMap T p q v h ≫ pullback.fst q (chart T) =
      pullback.fst p (chart T) ≫ v := pullback.lift_fst _ _ _

@[reassoc] private theorem chartMap_snd {Y Z : Scheme.{0}}
    (p : Y ⟶ S (A := A)) (q : Z ⟶ S (A := A)) (v : Y ⟶ Z) (h : v ≫ q = p) :
    actualAffineConductorChartMap T p q v h ≫ pullback.snd q (chart T) =
      pullback.snd p (chart T) := pullback.lift_snd _ _ _

private abbrev topTensor {Y : Scheme.{0}} [IsAffine Y] (p : Y ⟶ S (A := A)) :=
  affineSectionTensorEquiv (IsPullback.of_hasPullback p (chart T))
    (⊤ : Y.Opens) (isAffineOpen_top Y)

private abbrev sectionIso {Y : Scheme.{0}} [IsAffine Y] (p : Y ⟶ S (A := A)) :
    let _ : Algebra A Γ(Y, ⊤) := (coefficient p).hom.toAlgebra
    CommRingCat.of (T ⊗[A] Γ(Y, ⊤)) ≅ Γ(chartOf T p, ⊤) := by
  let _ : Algebra A Γ(Y, ⊤) := (coefficient p).hom.toAlgebra
  let _ : Algebra T Γ(pullback p (chart T), pullback.fst p (chart T) ⁻¹ᵁ (⊤ : Y.Opens)) :=
    (affineGroundConstants (pullback.snd p (chart T))
      (pullback.fst p (chart T) ⁻¹ᵁ (⊤ : Y.Opens))).hom.toAlgebra
  exact (topTensor T p).toRingEquiv.toCommRingCatIso

private theorem sectionIso_natural {Y Z : Scheme.{0}} [IsAffine Y] [IsAffine Z]
    (p : Y ⟶ S (A := A)) (q : Z ⟶ S (A := A)) (v : Y ⟶ Z) (h : v ≫ q = p) :
    let _ : Algebra A Γ(Y, ⊤) := (coefficient p).hom.toAlgebra
    let _ : Algebra A Γ(Z, ⊤) := (coefficient q).hom.toAlgebra
    (sectionIso T q).hom ≫ (actualAffineConductorChartMap T p q v h).appTop =
      CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id A T)
        (actualAffineConductorSectionAlgHom p q v h)).toRingHom ≫ (sectionIso T p).hom := by
  let _ : Algebra A Γ(Y, ⊤) := (coefficient p).hom.toAlgebra
  let _ : Algebra A Γ(Z, ⊤) := (coefficient q).hom.toAlgebra
  let t := actualAffineConductorChartMap T p q v h
  let d := actualAffineConductorSectionAlgHom p q v h
  let p' := pullback.snd p (chart T)
  let q' := pullback.snd q (chart T)
  apply ConcreteCategory.hom_ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => exact (map_add _ _ _).trans (by rw [hx, hy, map_add])
  | tmul r s =>
    change t.appTop (topTensor T q (r ⊗ₜ[A] s)) =
      topTensor T p ((Algebra.TensorProduct.map (AlgHom.id A T) d) (r ⊗ₜ[A] s))
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      affineSectionTensorEquiv_tmul, affineSectionTensorEquiv_tmul, map_mul]
    congr 1
    · exact ConcreteCategory.congr_hom (coefficient_appTop p' q' t (chartMap_snd T p q v h)) r
    · have hf : t ≫ pullback.fst q (chart T) = pullback.fst p (chart T) ≫ v :=
        chartMap_fst T p q v h
      exact congrArg (fun u : chartOf T p ⟶ Z ↦ u.appTop s) hf

variable {W N D : Scheme.{0}} [IsAffine W] [IsAffine N] [IsAffine D]
  (a : W ⟶ N) (b : W ⟶ D) (f : N ⟶ S (A := A)) (g : D ⟶ S (A := A))
  (h : a ≫ f = b ≫ g)

private abbrev w := a ≫ f

/-- The four exact maps of the conductor square on the prescribed
affine base chart. -/
abbrev ActualAffineConductorChartSectionsPullback :=
  IsPullback (actualAffineConductorChartMap T f (𝟙 _) f (Category.comp_id f)).appTop
    (actualAffineConductorChartMap T g (𝟙 _) g (Category.comp_id g)).appTop
    (actualAffineConductorChartMap T (w a f) f a rfl).appTop
    (actualAffineConductorChartMap T (w a f) g b h.symm).appTop

set_option maxHeartbeats 2400000 in
-- Each true chart section map is compared with its tensor product along the original affine ground.
/-- Exact section pullbacks on the actual finite jointly surjective
flat affine charts give the original affine section pullback. -/
theorem actualAffineConductorSectionPullback_of_chartCover {ι : Type} [Finite ι]
    (T : ι → Type) [∀ i, CommRing (T i)] [∀ i, Algebra A (T i)] [∀ i, Module.Flat A (T i)]
    (cover : ∀ p : PrimeSpectrum A, ∃ (i : ι) (x : PrimeSpectrum (T i)),
      x.comap (algebraMap A (T i)) = p)
    (H : ∀ i, ActualAffineConductorChartSectionsPullback (T i) a b f g h) :
    IsPullback f.appTop g.appTop a.appTop b.appTop := by
  let X := S (A := A)
  let R := Γ(X, ⊤)
  let _ : Algebra A R := (coefficient (𝟙 X)).hom.toAlgebra
  let _ : Algebra A Γ(N, ⊤) := (coefficient f).hom.toAlgebra
  let _ : Algebra A Γ(D, ⊤) := (coefficient g).hom.toAlgebra
  let _ : Algebra A Γ(W, ⊤) := (coefficient (w a f)).hom.toAlgebra
  let f₀ := actualAffineConductorSectionAlgHom f (𝟙 X) f (Category.comp_id f)
  let g₀ := actualAffineConductorSectionAlgHom g (𝟙 X) g (Category.comp_id g)
  let a₀ := actualAffineConductorSectionAlgHom (w a f) f a rfl
  let b₀ := actualAffineConductorSectionAlgHom (w a f) g b h.symm
  have w₀ : a₀.comp f₀ = b₀.comp g₀ := by
    apply AlgHom.ext
    intro x
    exact congrArg (fun v : W ⟶ X ↦ v.appTop x) h
  apply actualAffineConductorRingPullback_of_finiteFlatCover A T f₀ g₀ a₀ b₀ w₀ cover
  intro i
  apply (H i).of_iso' (sectionIso (T i) (𝟙 X)) (sectionIso (T i) f)
    (sectionIso (T i) g) (sectionIso (T i) (w a f))
  · exact sectionIso_natural (T i) f (𝟙 X) f (Category.comp_id f)
  · exact sectionIso_natural (T i) g (𝟙 X) g (Category.comp_id g)
  · exact sectionIso_natural (T i) (w a f) f a rfl
  · exact sectionIso_natural (T i) (w a f) g b h.symm

/-- An actual affine étale chart with its original section comparison. -/
structure ActualAffineConductorSectionEtaleChart where
  R : Type
  [ring : CommRing R]
  [algebra : Algebra A R]
  [etale : Algebra.Etale A R]
  sectionPullback : ActualAffineConductorChartSectionsPullback R a b f g h

attribute [instance] ActualAffineConductorSectionEtaleChart.ring
  ActualAffineConductorSectionEtaleChart.algebra ActualAffineConductorSectionEtaleChart.etale

set_option maxHeartbeats 1600000 in
-- Choose a finite cover from the original ranges of the given étale affine charts.
/-- It suffices to give a genuine affine étale chart with the exact
section pullback around each original point. -/
theorem actualAffineConductorSectionPullback_of_etaleNeighbourhoods
    (H : ∀ x : PrimeSpectrum A, ∃ c : ActualAffineConductorSectionEtaleChart a b f g h,
      ∃ y : PrimeSpectrum c.R, y.comap (algebraMap A c.R) = x) :
    IsPullback f.appTop g.appTop a.appTop b.appTop := by
  classical
  let C (x : PrimeSpectrum A) := (H x).choose
  let m (x : PrimeSpectrum A) := chart (A := A) (C x).R
  have hEt (x : PrimeSpectrum A) : Etale (m x) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr inferInstance)
  have hOpen (x : PrimeSpectrum A) : IsOpen (Set.range (m x)) :=
    let _ : Etale (m x) := hEt x
    (m x).isOpenMap.isOpen_range
  have hCov : (Set.univ : Set (PrimeSpectrum A)) ⊆ ⋃ x, Set.range (m x) := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, (H x).choose_spec⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ Set.range (m x)) hOpen hCov
  let Ts (i : ↥s) := (C i.val).R
  have hS (x : PrimeSpectrum A) : ∃ (i : ↥s) (y : PrimeSpectrum (Ts i)),
      y.comap (algebraMap A (Ts i)) = x := by
    obtain ⟨i, hi, yi, hYi⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨⟨i, hi⟩, yi, hYi⟩
  exact actualAffineConductorSectionPullback_of_chartCover a b f g h Ts hS
    (fun i ↦ (C i.val).sectionPullback)

end WP.AlgebraicGeometry.MarkedCurves
