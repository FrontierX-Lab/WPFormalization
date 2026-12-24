import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningChamberTransport
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningRootShear

/-! The root shear conjugates each literal side pairing at the paired
points. This is required in both directions to construct a homeomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Brownian.BC.Geometry
open Common WP.V5.CuspOpening SideDevelopment

variable {t : FiniteTree} (D : DevelopingAtlas (.inl t)) {d : ℝ}

theorem opening_root_shear_closed_exterior (hd : 0 ≤ d) (v : OpeningFoldIndex t) (s : Bool)
    (z : ℍ) :
    openingRootShear d hd z ∈ closure (openingFoldExterior D d v s) ↔
      z ∈ closure (openingFoldExterior D 0 v s) := by
  let S := openingRootShear d hd
  have he : S ⁻¹' openingFoldExterior D d v s = openingFoldExterior D 0 v s :=
    Set.ext fun w => opening_root_shear_exterior D hd w v s
  change z ∈ S ⁻¹' closure (openingFoldExterior D d v s) ↔ _
  rw [S.isOpenMap.preimage_closure_eq_closure_preimage S.continuous,he]

theorem old_opening_fold_closures_disjoint :
    Pairwise fun i j : OpeningFoldIndex t × Bool =>
      Disjoint (closure (openingFoldExterior D 0 i.1 i.2))
        (closure (openingFoldExterior D 0 j.1 j.2)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro z hi hj
  exact disjoint_left.mp (pairwise_disjoint_opening_fold_exterior_closures D one_pos hij)
    ((opening_root_shear_closed_exterior D zero_le_one _ _ z).mpr hi)
    ((opening_root_shear_closed_exterior D zero_le_one _ _ z).mpr hj)

private theorem shear_nonroot_closed (hd : 0 ≤ d) {v : OpeningFoldIndex t}
    (hv : v.val ≠ rootVertex _) (s : Bool) {z : ℍ}
    (hz : z ∈ closure (openingFoldExterior D 0 v s)) : openingRootShear d hd z = z := by
  have h : openingFoldExterior D 0 v s ⊆ {w | openingRootShear d hd w = w} :=
    fun _ hw => opening_root_shear_fixed hd
      (.inl (opening_other_exterior_under_old_root D 0 hv s hw).1.le)
  exact closure_minimal h (isClosed_eq (openingRootShear d hd).continuous continuous_id) hz

private theorem opening_generator_closure {v : OpeningFoldIndex t} (d : ℝ)
    {z : ℍ} (hz : openingFoldGenerator D d v • z ∈ openingPhysicalChamber D d) :
    z ∈ closure (openingFoldExterior D d v false) := by
  have he := opening_pairing_closure D d (v,false) hz
  change (openingFoldGenerator D d v)⁻¹ • (openingFoldGenerator D d v • z) ∈
    closure (openingFoldExterior D d v false) at he
  rwa [inv_smul_smul] at he

private theorem shear_paired_point (hd : 0 ≤ d) (v : OpeningFoldIndex t) (z : ℍ)
    (hz : z ∈ openingPhysicalChamber D 0) (hs : z ∈ closure (openingFoldExterior D 0 v false)) :
    openingRootShear d hd (openingFoldGenerator D 0 v • z) =
      openingFoldGenerator D d v • openingRootShear d hd z := by
  classical
  have hr : openingFoldGenerator D 0 v • z ∈ closure (openingFoldExterior D 0 v true) :=
    opening_pairing_closure D 0 (v,true) hz
  by_cases hv : v.val = rootVertex _
  · have hs' : openingFoldExterior D 0 v false = {w : ℍ | w.re < 0} := by
      rw [openingFoldExterior,ite_eq_left hv]
      ext w
      change 0 * (w.re ^ 2 + w.im ^ 2) + w.re < 0 ↔ w.re < 0
      simp
    have ht' : openingFoldExterior D 0 v true = {w : ℍ | 1 < w.re} := by
      rw [openingFoldExterior,ite_eq_left hv]
      rfl
    have hge : z ∉ openingFoldExterior D 0 v false :=
      (mem_openingPhysicalChamber_iff D 0 z).mp hz v false
    rw [hs'] at hs hge
    rw [ht'] at hr
    have hle : z.re ≤ 0 :=
      closure_minimal (fun _ (h : _ < _) => h.le)
        (isClosed_le UpperHalfPlane.continuous_re continuous_const) hs
    have hr' : 1 ≤ (openingFoldGenerator D 0 v • z).re :=
      closure_minimal (fun _ (h : _ < _) => h.le)
        (isClosed_le continuous_const UpperHalfPlane.continuous_re) hr
    rw [opening_root_shear_fixed hd (.inr hr'),openingFoldGenerator,ite_eq_left hv,
      openingFoldGenerator,ite_eq_left hv,mk_smul,mk_smul]
    exact (opening_root_shear_left hd (le_antisymm hle (le_of_not_gt hge))).symm
  · rw [shear_nonroot_closed D hd hv true hr,shear_nonroot_closed D hd hv false hs,
      openingFoldGenerator,ite_eq_right hv,openingFoldGenerator,ite_eq_right hv]

theorem opening_shear_generator (hd : 0 ≤ d) (v : OpeningFoldIndex t) (z : ℍ)
    (hz : z ∈ openingPhysicalChamber D 0)
    (hp : openingFoldGenerator D 0 v • z ∈ openingPhysicalChamber D 0) :
    openingRootShear d hd (openingFoldGenerator D 0 v • z) =
      openingFoldGenerator D d v • openingRootShear d hd z :=
  shear_paired_point D hd v z hz (opening_generator_closure D 0 hp)

theorem opening_shear_inverse_generator (hd : 0 ≤ d) (v : OpeningFoldIndex t) (z : ℍ)
    (hz : z ∈ openingPhysicalChamber D d)
    (hp : openingFoldGenerator D d v • z ∈ openingPhysicalChamber D d) :
    (openingRootShear d hd).symm (openingFoldGenerator D d v • z) =
      openingFoldGenerator D 0 v • (openingRootShear d hd).symm z := by
  let S := openingRootShear d hd
  have hz' : S.symm z ∈ openingPhysicalChamber D 0 :=
    (opening_root_shear_chamber D hd _).mp (by
      change S (S.symm z) ∈ _
      rwa [S.apply_symm_apply])
  have hs : S.symm z ∈ closure (openingFoldExterior D 0 v false) := by
    apply (opening_root_shear_closed_exterior D hd v false _).mp
    change S (S.symm z) ∈ _
    rw [S.apply_symm_apply]
    exact opening_generator_closure D d hp
  apply S.injective
  change S (S.symm _) = S _
  rw [S.apply_symm_apply]
  have h := shear_paired_point D hd v (S.symm z) hz' hs
  change S _ = _ • S (S.symm z) at h
  rwa [S.apply_symm_apply,eq_comm] at h

end WP.V5.Brownian.BC.OpeningHead
