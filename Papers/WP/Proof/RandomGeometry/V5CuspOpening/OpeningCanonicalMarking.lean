import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningChamberAtlases
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningRootShearPairings
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningPositiveCuspExhaustion
import Papers.WP.Proof.Topology.PlaneIsotopyFromLocalIdentity

/-! Geometric marking of the actual opened finite surface by stretching
one side and extending over the two complete developed tessellations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Brownian.BC.Geometry Common SideDevelopment VertexRoot
open WP.V5.CuspOpening WP.V5.DenseGeometry

/-- The entire two developed planes are identified by the explicit
root shear on the original chamber and the specified word change. -/
theorem opening_root_shear_extension (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    {d : ℝ} (hd : 0 < d) :
    let D := R.geometry.atlas
    ∃ f : ℍ ≃ₜ ℍ, ∀ a z, z ∈ openingPhysicalChamber D 0 →
      f (openingFoldHom D 0 a • z) = openingFoldHom D d a • openingRootShear d hd.le z := by
  intro D
  let A := oldOpeningChamberAtlas t R
  let B := positiveOpeningChamberAtlas t R hd
  let S := openingRootShear d hd.le
  obtain ⟨f,hf,hef⟩ := A.continuous_extension (old_opening_fold_closures_disjoint D)
    S (opening_shear_generator D hd.le)
  obtain ⟨g,hg,heg⟩ := B.continuous_extension
    (pairwise_disjoint_opening_fold_exterior_closures D hd)
    S.symm (opening_shear_inverse_generator D hd.le)
  have hL : Function.LeftInverse g f := by
    intro z
    obtain ⟨a,w,hw,rfl⟩ := A.representative z
    change g (f (openingFoldHom D 0 a • w)) = openingFoldHom D 0 a • w
    have hS : S w ∈ openingPhysicalChamber D d := (opening_root_shear_chamber D hd.le w).mpr hw
    rw [hef a w hw,heg a (S w) hS,S.symm_apply_apply]
  have hR : Function.RightInverse g f := by
    intro z
    obtain ⟨a,w,hw,rfl⟩ := B.representative z
    change f (g (openingFoldHom D d a • w)) = openingFoldHom D d a • w
    have hS : S.symm w ∈ openingPhysicalChamber D 0 := by
      apply (opening_root_shear_chamber D hd.le _).mp
      change S (S.symm w) ∈ _
      rwa [S.apply_symm_apply]
    rw [heg a w hw,hef a (S.symm w) hS,S.apply_symm_apply]
  exact ⟨⟨⟨f,g,hL,hR⟩,hf,hg⟩,hef⟩

theorem opening_marking_on_word {t : FiniteTree}
    (D : DevelopingAtlas (.inl t)) (H : HolonomyRegularity D)
    (d : ℝ) (hd : 0 ≤ d) (a : FreeGroup (OpeningFoldIndex t)) (b : Deck (actualGroup D H))
    (hb : openingFoldHom D 0 a = (b : PSL2)) :
    (openingDeckMarking D (H := H) d hd b : PSL2) = openingFoldHom D d a := by
  have h0 : (openingFoldHom D 0).range = Deck (actualGroup D H) :=
    openingFoldGroup_zero_eq_old_holonomy D
  let e := MonoidHom.ofInjective (openingFoldHom_injective D (show (0 : ℝ) ≤ 0 from le_rfl))
  have he : b = MulEquiv.subgroupCongr h0 (e a) := Subtype.ext hb.symm
  rw [he]
  have hs : (MulEquiv.subgroupCongr h0.symm) (MulEquiv.subgroupCongr h0 (e a)) = e a := by
    apply Subtype.ext
    rfl
  change openingFoldHom D d (e.symm ((MulEquiv.subgroupCongr h0.symm)
    (MulEquiv.subgroupCongr h0 (e a)))) = _
  rw [hs,e.symm_apply_apply]

private theorem opening_shear_isotopy {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    {d : ℝ} (hd : 0 ≤ d) (f : ℍ ≃ₜ ℍ)
    (hf : ∀ z ∈ openingPhysicalChamber D 0, f z = openingRootShear d hd z) :
    IsotopicToIdentity f := by
  have hp : ValidAddress (.inl t) [] := by simp [ValidAddress,trace]
  let v := addressVertex (.inl t) [] hp
  let U := (fun z : ℍ => D.chart v • z) '' developedTriangleInterior
  have hU : IsOpen U := (Homeomorph.smul (D.chart v)).isOpenMap _
    isOpen_developedTriangleInterior
  obtain ⟨z,hz⟩ := developedTriangleInterior_nonempty
  apply WP.Topology.PlaneIsotopy.isotopicToIdentity_of_eventuallyEq f (D.chart v • z)
  have hu : D.chart v • z ∈ U := ⟨z,hz,rfl⟩
  filter_upwards [hU.mem_nhds hu] with w hw
  obtain ⟨x,hx,rfl⟩ := hw
  change f (D.chart v • x) = D.chart v • x
  rw [hf _ (old_developed_interior_in_chamber D v hx)]
  exact opening_root_shear_fixed hd (.inl ((old_root_exterior_mem_iff _).mp
    (actual_developed_inner_tree_in_root_half_disk D [] hp (hx 0))).le)

/-- A geometric marking of the literal positive degree-one replacement,
with the exact old marking on every word and an explicit isotopy. -/
theorem opening_positive_canonical_marking (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) {d : ℝ} (hd : 0 < d) :
    HasGeometricMarking (openingOldReference R) (openingFoldRepresentation R d hd.le) := by
  let D := R.geometry.atlas
  obtain ⟨f,hf⟩ := opening_root_shear_extension t R hd
  refine ⟨f,opening_shear_isotopy D hd.le f ?_,?_⟩
  · intro z hz
    simpa only [map_one,one_smul] using hf 1 z hz
  · intro b z
    obtain ⟨a,ha⟩ := old_opening_deck_word R b
    obtain ⟨q,w,hw,rfl⟩ := (oldOpeningChamberAtlas t R).representative z
    change f ((b : PSL2) • (openingFoldHom D 0 q • w)) =
      (openingDeckMarking D (H := R.geometry.holonomy) d hd.le b : PSL2) •
        f (openingFoldHom D 0 q • w)
    rw [opening_marking_on_word D R.geometry.holonomy d hd.le a b ha,← ha,
      ← mul_smul,← map_mul,hf _ _ hw,hf _ _ hw,map_mul,mul_smul]

/-- The physical one-boundary representation from the actual old labelled
atlas. All mixed-end admissibility fields are obtained on this same group. -/
def canonicalOpeningMarkedRepresentation (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    {L : ℝ} (hL : 0 < L) :
    BorderedWP.MarkedRepresentation (R := openingOldReference R) R.cusps.peripheral
      (oneBoundaryLengths (t.val.1.numLeaves + 2) L) :=
  ⟨openingFoldRepresentation R (openingStrength L) (openingStrength_pos hL).le,
    (actual_opening_mixed_admissible_iff_marking t R hL).mpr
      (opening_positive_canonical_marking t R (openingStrength_pos hL))⟩

end WP.V5.Brownian.BC.OpeningHead
