import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNodeBranches
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPointOpenLift

/-! An étale image containing a limit contains all sufficiently close fibre products. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing

open Forget.Fibre.Jet Polynomial PencilSlice
local notation "k" => Spec (CommRingCat.of ℂ)

open Filter
local notation "o" => IsLocalRing.closedPoint ℂ
variable {I : Type} {l : Ultrafilter I} {T B S Z : Scheme.{0}}

theorem pair_converges [IsAffine T] [IsAffine B] [IsAffine S] {p : T ⟶ S} {q : B ⟶ S}
    {u : I → Point T} {v : I → Point B} {a : Point T} {b : Point B}
    (hu : PointLimit u l a) (hv : PointLimit v l b)
    (he : a ≫ p = b ≫ q) (h : ∀ᶠ i in (l : Filter I), u i ≫ p = v i ≫ q) :
    ∃ w : I → Point (pullback p q), PointLimit w l (pullback.lift a b he) ∧
      ∀ᶠ i in (l : Filter I), w i ≫ pullback.fst p q = u i ∧ w i ≫ pullback.snd p q = v i := by
  classical
  let w (i : I) := if e : u i ≫ p = v i ≫ q then pullback.lift _ _ e
    else pullback.lift a b he
  have he' : ∀ᶠ i in (l : Filter I), w i ≫ pullback.fst p q = u i ∧
      w i ≫ pullback.snd p q = v i := by
    filter_upwards [h] with i hi
    unfold w
    rw [dite_eq_left hi,pullback.lift_fst,pullback.lift_snd]
    exact ⟨rfl,rfl⟩
  obtain ⟨z,hz,h₁,h₂⟩ := finite_pair_limit (𝟙 (pullback p q)) (w := w)
    (hu.congr (he'.mono fun i hi => by rw [Category.id_comp]; exact hi.1.symm))
    (hv.congr (he'.mono fun i hi => by rw [Category.id_comp]; exact hi.2.symm))
  have hz' : z = pullback.lift a b he := by
    rw [Category.id_comp] at h₁ h₂
    exact pullback.hom_ext (h₁.trans (pullback.lift_fst _ _ he).symm)
      (h₂.trans (pullback.lift_snd _ _ he).symm)
  exact ⟨w,hz' ▸ hz,he'⟩

theorem open_near [IsAffine T] {w : I → Point T} {z : Point T}
    (hw : PointLimit w l z) {U : Set ↥T} (hU : IsOpen U) (hz : z o ∈ U) :
    ∀ᶠ i in (l : Filter I), w i o ∈ U := by
  let V : T.Opens := ⟨U,hU⟩
  have h : Set.range z ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim x o]
    exact hz
  obtain ⟨v,_,hv⟩ := hw.open_lift V.ι (IsOpenImmersion.lift_fac _ _ h)
  filter_upwards [hv] with i hi
  rw [← hi]
  exact (v i o).property


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing
