import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeBranchOrder

/-! The distinguished complex point and both branch frames on the localized actual chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing

open Forget.Fibre.Jet PencilSlice StableMarkedFamilyOver Forget.Fibre StableReal
local notation "k" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

attribute [local instance] ActualRelativeStandardNodeChart.coeffRing
  ActualRelativeStandardNodeChart.vEtale ActualRelativeStandardNodeChart.nEtale

variable {g n : ℕ} (h : 2 < 2 * g + n) (i : Charts h)
local notation "F" => StableMarkedFamilyOver.family (families h i)
local notation "p" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable (F))

variable {Z : Scheme.{0}} {j : Z ⟶ (families h i).family.prestable.curve} [Etale j]
    (C : ActualRelativeStandardNodeChart (families h i).family.prestable.projection j) (m : k ⟶ Z)

theorem node_special_zero (s : k ⟶ (families h i).base) (hs : s ≫ (families h i).ground = 𝟙 _)
    (z : k ⟶ pullback (p) s) (hz : z ≫ pullback.snd (p) s = 𝟙 _)
    (hn : ¬ SmoothAt (pullback.snd (p) s) (z o)) (hm : m ≫ j = z ≫ pullback.fst (p) s) :
    pull (special C m) C.smoothing = 0 := by
  have hc : ∀ L : StableMarkedCurveFamily D g n, AtlasAt (families h) Jet.base L := by
    intro L
    exact StableReal.covers h Jet.base L
  obtain ⟨t,ht,_,hno,_⟩ := SmoothingDensity.independent_tangent (families h) i s hs z hz hn hc
  have he : red ≫ t = special C m ≫ C.v := by
    rw [ht,special,Category.assoc,Category.assoc,← C.projection_eq,← Category.assoc,hm,
      Category.assoc,pullback.condition,← Category.assoc,hz,Category.id_comp]
  obtain ⟨u,hu,hu'⟩ := Jet.lift C.v t (special C m) he
  have hfail : ¬ ∃ v, red ≫ v = m ≫ j ∧ v ≫ (p) = u ≫ C.v := by
    rw [hu',hm]
    exact hno
  rw [lift_iff C m _ hu] at hfail
  obtain ⟨hx,_⟩ := obstruction _ _ _ (reduced C m u hu) hfail
  rw [special,pull,← Category.assoc,Spec.preimage_comp,relativeAffineNodeProjection,
    Spec.preimage_map]
  change pull (m ≫ C.n) (algebraMap _ _ _) = _
  rw [← coordinate_relation,map_mul]
  exact mul_eq_zero_of_left hx _

open GRR

private theorem localized_point {R : Type} [CommRing R] (a r : R) (φ : R →+* ℂ)
    (hφ : φ a = 0) (hr : φ r ≠ 0) :
    let S := Localization.Away r
    let b := algebraMap R S a
    let T := NodeTensor.CoordinateRing S b
    ∃ f : T →+* ℂ, (f.comp (algebraMap S T)).comp (algebraMap R S) = φ ∧
      singular (standard b) ≤ RingHom.ker f := by
  let S := Localization.Away r
  let b := algebraMap R S a
  let T := NodeTensor.CoordinateRing S b
  let q : S →+* ℂ := IsLocalization.Away.lift r (isUnit_iff_ne_zero.mpr hr)
  have he (v : R) : q (algebraMap R S v) = φ v := IsLocalization.Away.lift_eq _ _ _
  let f := Ideal.Quotient.lift (baseIdeal b) q (show baseIdeal b ≤ RingHom.ker q by
    rw [baseIdeal,Ideal.span_le,Set.singleton_subset_iff]
    exact (he a).trans hφ)
  refine ⟨f.comp (atNode b).toRingHom,?_,?_⟩
  · ext v
    change f (atNode b (algebraMap S T (algebraMap R S v))) = φ v
    rw [AlgHom.commutes]
    exact he v
  change branchIdeal b ≤ _
  rw [branchIdeal,Ideal.span_le]
  intro z hz
  change f (atNode b z) = 0
  rcases hz with rfl | hz
  · rw [atNode_x,map_zero]
  rw [Set.mem_singleton_iff.mp hz,atNode_y,map_zero]

set_option maxHeartbeats 1300000 in
-- Instantiate the coefficient localization selected for this singular point.
theorem smoothing_branches (s : k ⟶ (families h i).base) (hs : s ≫ (families h i).ground = 𝟙 _)
    (z : k ⟶ pullback (p) s) (hz : z ≫ pullback.snd (p) s = 𝟙 _)
    (hn : ¬ SmoothAt (pullback.snd (p) s) (z o)) :
    ∃ (Z : Scheme.{0}) (j : Z ⟶ (F).prestable.curve)
      (C : ActualRelativeStandardNodeChart (p) j) (m : k ⟶ Z) (r : C.coeff),
      Etale j ∧ m ≫ j = z ≫ pullback.fst (p) s ∧ pull (special C m) r ≠ 0 ∧
        let S := Localization.Away r
        let a := algebraMap C.coeff S C.smoothing
        let A := NodeTensor.CoordinateRing S a
        let c := standard a
        Function.Bijective (conormal c) ∧
        ∃ f : A →+* ℂ, (f.comp (algebraMap S A)).comp (algebraMap C.coeff S) =
            pull (special C m) ∧ singular c ≤ RingHom.ker f ∧
          ∀ (L : Type) [CommRing L] (d : ActualAffineRelativeNodeChartMaps S L A),
            ∃ u v q t : A, u * GRR.x c + v * GRR.y c = GRR.x d ∧
              q * GRR.x c + t * GRR.y c = GRR.y d ∧
              ((f (c.frameUnit d) = 1 ∧ f u ≠ 0 ∧ f v = 0 ∧ f q = 0 ∧ f t ≠ 0) ∨
               (f (c.frameUnit d) = -1 ∧ f u = 0 ∧ f v ≠ 0 ∧ f q ≠ 0 ∧ f t = 0)) := by
  obtain ⟨Z,j,C,m,r,hj,hm,hr,ha,_⟩ := node_atlas h i s hs z hz hn
  let a := algebraMap C.coeff (Localization.Away r) C.smoothing
  obtain ⟨f,hf,hk⟩ := localized_point C.smoothing r (pull (special C m))
    (node_special_zero h i C m s hs z hz hn hm) hr
  refine ⟨Z,j,C,m,r,hj,hm,hr,conormal_bijective (standard a) ha,f,hf,hk,?_⟩
  intro L _ d
  exact ordered_axes (standard a) d ha f hk

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing
