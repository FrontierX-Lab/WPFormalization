import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePencilFibre

/-! A section is a generator on an entire affine frame if it is one
on the first pencil chart and the remaining locus is outside the divisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {K : Type} [Field K] {X : Scheme.{0}} {ι : Type}
    (q : X ⟶ pt K) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

variable (I : X.IdealSheafData) {U : X.Opens} (hU : IsAffineOpen U)
    (b z : Γ(X, U))

private theorem by_restriction {J L : Ideal Γ(X, U)}
    (h : U ≤ X.basicOpen b ⊔ X.basicOpen z)
    (he : ∀ r ∈ ({b,z} : Set Γ(X, U)),
      J.map (openCoefficientRestriction (X.basicOpen_le r)) ≤
        L.map (openCoefficientRestriction (X.basicOpen_le r))) (hu : IsAffineOpen U) :
    J ≤ L := by
  have hs : Ideal.span ({b,z} : Set Γ(X, U)) = ⊤ := by
    rw [← hu.self_le_iSup_basicOpen_iff]
    exact h.trans (sup_le (le_iSup (fun i : ({b,z} : Set Γ(X, U)) => X.basicOpen i.val)
      ⟨b,by simp⟩) (le_iSup (fun i : ({b,z} : Set Γ(X, U)) =>
      X.basicOpen i.val) ⟨z,by simp⟩))
  have inst := hu.isLocalization_basicOpen
  refine Submodule.le_of_isLocalized_span _ hs (fun i => Γ(X, X.basicOpen i.1))
    (fun i => Algebra.linearMap Γ(X, U) Γ(X, X.basicOpen i.1)) ?_
  intro r
  simp only [← Submodule.restrictScalars_localized' Γ(X, X.basicOpen r.1),
    Ideal.localized'_eq_map, RingHom.algebraMap_toAlgebra]
  exact he r.1 r.2

private theorem ideal_top_on_disjoint (V : X.affineOpens)
    (h : Disjoint (I.support : Set X) (V.val : Set X)) : I.ideal V = ⊤ := by
  apply PrimeSpectrum.zeroLocus_empty_iff_eq_top.mp
  have hDisj := I.coe_support_inter V
  have hImage := V.property.fromSpec_image_zeroLocus (I.ideal V)
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hx' : V.property.fromSpec x ∈ X.zeroLocus (U := V.val) (I.ideal V) ∩ (V.val : Set X) := by
    rw [← hImage]
    exact ⟨x, hx, rfl⟩
  rw [← hDisj, Set.disjoint_iff_inter_eq_empty.mp h] at hx'
  exact hx'

theorem local_support (hz : I.ideal ⟨U, hU⟩ = Ideal.span {z}) {x : X} (hx : x ∈ U) :
    x ∈ I.support ↔ x ∉ X.basicOpen z := by
  have h := I.coe_support_inter ⟨U, hU⟩
  rw [hz, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton] at h
  have ht := Set.ext_iff.mp h x
  change x ∈ I.support ∧ x ∈ U ↔ x ∉ X.basicOpen z ∧ x ∈ U at ht
  simpa only [hx, and_true] using ht

set_option maxHeartbeats 1000000 in
-- Compare both ideals in the two principal localizations of the original ring.
theorem extend_ideal
    (h : U ≤ X.basicOpen b ⊔ X.basicOpen z)
    (hs : (I.support : Set X) ∩ U ⊆ X.basicOpen b)
    (he : I.ideal ⟨_, hU.basicOpen b⟩ =
      Ideal.span {openCoefficientRestriction (X.basicOpen_le b) z}) :
    I.ideal ⟨U, hU⟩ = Ideal.span {z} := by
  have hd : Disjoint (I.support : Set X) (X.basicOpen z : Set X) := by
    apply Set.disjoint_left.mpr
    intro x hi hx
    have hx' := hs (show x ∈ (I.support : Set X) ∩ U from ⟨hi,X.basicOpen_le z hx⟩)
    have hn := (local_support I (hU.basicOpen b) _ he hx').mp hi
    apply hn
    change x ∈ X.basicOpen (X.presheaf.map (homOfLE (X.basicOpen_le b)).op z)
    rw [Scheme.basicOpen_res]
    exact ⟨hx',hx⟩
  have hh (r) (hr : r ∈ ({b,z} : Set Γ(X, U))) :
      (I.ideal ⟨U, hU⟩).map (openCoefficientRestriction (X.basicOpen_le r)) =
        (Ideal.span {z}).map (openCoefficientRestriction (X.basicOpen_le r)) := by
    erw [I.map_ideal (U := ⟨_, hU.basicOpen r⟩) (V := ⟨_, hU⟩) (X.basicOpen_le r),
      Ideal.map_span, Set.image_singleton]
    rcases hr with rfl | hr
    · exact he
    · have hr' : r = z := hr
      subst r
      rw [ideal_top_on_disjoint I _ hd]
      exact (Ideal.span_singleton_eq_top.mpr
        (X.toRingedSpace.isUnit_res_basicOpen z)).symm
  exact le_antisymm (by_restriction b z h (fun r hr => (hh r hr).le) hU)
    (by_restriction b z h (fun r hr => (hh r hr).ge) hU)

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
