import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNodeOrigin

/-! The first derivative of a vanishing node parameter vanishes on any smooth fibre. -/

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


open Filter Forget.Fibre
open scoped _root_.Topology
local notation "o" => IsLocalRing.closedPoint ℂ

variable {S Z : Scheme.{0}} {g n d : ℕ} (F : StableMarkedCurveFamily S g n)
local notation "p" => F.prestable.projection

variable {j : Z ⟶ F.prestable.curve} [Etale j]
    (C : ActualRelativeStandardNodeChart F.prestable.projection j)

attribute [local instance] ActualRelativeStandardNodeChart.coeffRing
  ActualRelativeStandardNodeChart.vEtale ActualRelativeStandardNodeChart.nEtale

theorem fibre_smooth (s : k ⟶ S) (hs : Smooth (pullback.snd p s)) (y : k ⟶ F.prestable.curve)
    (hy : y ≫ p = s) :
    letI := F.prestable.lfp
    y o ∈ (p).smoothLocus := by
  subst s
  let _ := F.prestable.lfp
  by_contra h
  apply nonsmooth_fibre_mark F y h
  let v := pullback.snd (p) (y ≫ p)
  let _ : Smooth (𝟙 _ ≫ v) := by rw [Category.id_comp]; exact hs
  exact actualNodal_smoothOpen_smoothAt v
    (F.prestable.geometricFibres ℂ (y ≫ p)).nodal (𝟙 _) _

theorem smooth_zero (m : k ⟶ Z) (hx : pull (m ≫ C.n) (first C.smoothing) = 0)
    (hy : pull (m ≫ C.n) (second C.smoothing) = 0)
    (s : k ⟶ S) (he : special C m ≫ C.v = s) (hs : Smooth (pullback.snd p s))
    (t : D ⟶ Spec (CommRingCat.of C.coeff)) (ht : red ≫ t = special C m) :
    (pull t C.smoothing).snd = 0 := by
  let _ := F.prestable.lfp
  have hp : (m ≫ j) ≫ p = s := by
    rw [Category.assoc,C.projection_eq]
    exact (by simpa only [special,Category.assoc] using he)
  have ha := dual_smooth_lift (p) (m ≫ j) (fibre_smooth F s hs _ hp)
    (t ≫ C.v) (by rw [← Category.assoc,ht,he,hp])
  exact (test _ _ _ (reduced C m t ht) hx hy).mp ((lift_iff C m t ht).mp ha)

theorem lift_zero (m : k ⟶ Z)
    (t : D ⟶ Spec (CommRingCat.of C.coeff)) (ht : red ≫ t = special C m)
    (hn : ¬ ∃ v : D ⟶ F.prestable.curve, red ≫ v = m ≫ j ∧ v ≫ p = t ≫ C.v) :
    pull (special C m) C.smoothing = 0 ∧
    ∃ r : C.coeff, pull (special C m) r ≠ 0 ∧
      ∀ u : k ⟶ Spec (CommRingCat.of C.coeff), pull u r ≠ 0 → pull u C.smoothing = 0 →
        ∀ y : D ⟶ Spec (CommRingCat.of C.coeff), red ≫ y = u →
          Smooth (pullback.snd p (u ≫ C.v)) → (pull y C.smoothing).snd = 0 := by
  rw [lift_iff C m _ ht] at hn
  obtain ⟨hx,hy⟩ := obstruction _ _ _ (reduced C m t ht) hn
  obtain ⟨r,hr,hr'⟩ := persists C.smoothing C.n m hx hy
  refine ⟨?_,r,hr,?_⟩
  · have he := factor_eq _ _ _ (reduced C m t ht)
    rw [hx,zero_mul] at he
    rw [← ht,pull,Spec.preimage_comp,red,sp,Spec.preimage_map]
    exact he
  intro u hu hu' y hy' hs
  obtain ⟨w,hw,hx',hz'⟩ := hr' u hu hu'
  exact smooth_zero F C w hx' hz' _ (by rw [special,hw]) hs y (by rw [special,hw,hy'])

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing
