import Papers.WP.Proof.Local.GenuineCutModuli.NativeChamberFunnelExtension
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChamberPositiveCusp

/-! The complete actual chamber cover has its exact intrinsic closed
chamber as a deformation retract, by collapsing the true outward funnels. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.Topology.ClosedCylinderEnds

variable {X ι : Type*} [TopologicalSpace X] [hFin : Finite ι]
  {K : Set X} {A : ι → Type*} [∀ i, TopologicalSpace (A i)]
  (S : ClosedCylinderEnds K A) (hK : IsClosed K)

include S hK hFin in
/-- Collapse the genuine radial coordinate to zero simultaneously in all
closed cylindrical ends, fixing the core pointwise throughout. -/
theorem exists_closedCylinderRadialDeformation :
    ∃ H : C(unitInterval × X,X), (∀ t (x : K), H (t,x.val) = x.val) ∧
      (∀ x, H (0,x) = x) ∧ (∀ x, H (1,x) ∈ K) := by
  let U : Option ι → Set X := fun j => j.elim K S.ends
  let V (j : Option ι) : Set (unitInterval × X) := univ ×ˢ U j
  have hU : ⋃ j, U j = univ := by
    rw [iUnion_option]
    exact S.covers
  have hV : ⋃ j, V j = univ := by
    change ⋃ j, univ ×ˢ U j = univ
    rw [← prod_iUnion,hU,univ_prod_univ]
  have hVC (j : Option ι) : IsClosed (V j) := isClosed_univ.prod (by cases j; exact hK; exact S.closed _)
  let d (i : ι) (t : unitInterval) (x : S.ends i) : ℝ := (1-t.val)*((S.chart i) x).1.val
  have hd (i : ι) (t : unitInterval) (x : S.ends i) : 0 ≤ d i t x :=
    mul_nonneg (sub_nonneg.mpr t.property.2) ((S.chart i) x).1.property
  let r (i : ι) (t : unitInterval) (x : S.ends i) : S.ends i :=
    (S.chart i).symm (⟨d i t x,hd i t x⟩,((S.chart i) x).2)
  have r_fixed (i : ι) (t : unitInterval) (x : S.ends i) (hx : x.val ∈ K) : r i t x = x := by
    have h := (S.zero_iff i x).mp hx
    change (S.chart i).symm _ = _
    apply (S.chart i).injective
    rw [(S.chart i).apply_symm_apply]
    apply Prod.ext
    · apply Subtype.ext
      simp [d,h]
    · rfl
  let g : ∀ j : Option ι, V j → X := fun j =>
    match j with
    | none => fun p => p.val.2
    | some i => fun p => (r i p.val.1 ⟨p.val.2,p.property.2⟩).val
  have hAgree (i j : Option ι) (p : unitInterval × X) (hi : p ∈ V i) (hj : p ∈ V j) :
      g i ⟨p,hi⟩ = g j ⟨p,hj⟩ := by
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact (congrArg Subtype.val (r_fixed j p.1 ⟨p.2,hj.2⟩ hi.2)).symm
    | some i =>
      cases j with
      | none => exact congrArg Subtype.val (r_fixed i p.1 ⟨p.2,hi.2⟩ hj.2)
      | some j =>
        by_cases he : i = j
        · subst j
          rfl
        · exact False.elim (Set.disjoint_left.mp (S.disjoint he) hi.2 hj.2)
  have hFam (j : Option ι) : Continuous (g j) := by
    cases j with
    | none => exact continuous_snd.comp continuous_subtype_val
    | some i =>
      let x (p : V (some i)) : S.ends i := ⟨p.val.2,p.property.2⟩
      have hx : Continuous x := (continuous_snd.comp continuous_subtype_val).subtype_mk _
      have hTime : Continuous (fun p : V (some i) => p.val.1.val) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
      have hRad : Continuous (fun p : V (some i) => ((S.chart i) (x p)).1.val) :=
        continuous_subtype_val.comp (((S.chart i).continuous.comp hx).fst)
      have hR : Continuous (fun p : V (some i) => (⟨d i p.val.1 (x p),hd i p.val.1 (x p)⟩ : Ici (0:ℝ))) :=
        ((continuous_const.sub hTime).mul hRad).subtype_mk _
      exact continuous_subtype_val.comp ((S.chart i).symm.continuous.comp
        (hR.prodMk ((S.chart i).continuous.comp hx).snd))
  have hCover (p : unitInterval × X) : ∃ i, p ∈ V i :=
    mem_iUnion.mp (hV.symm ▸ mem_univ p)
  let H (p : unitInterval × X) := g (hCover p).choose ⟨p,(hCover p).choose_spec⟩
  have hEq (i : Option ι) (p : unitInterval × X) (hp : p ∈ V i) : H p = g i ⟨p,hp⟩ :=
    hAgree _ i p (hCover p).choose_spec hp
  have hContOn (i : Option ι) : ContinuousOn H (V i) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert hFam i using 1
    exact funext (fun p => hEq i p.val p.property)
  have hCont := (locallyFinite_of_finite V).continuousOn_iUnion hVC hContOn
  rw [hV,continuousOn_univ] at hCont
  refine ⟨⟨H,hCont⟩,fun t x => hEq none (t,x.val) ⟨mem_univ _,x.property⟩,?_⟩
  constructor
  · intro x
    obtain ⟨j,hj⟩ := hCover (0,x)
    change H (0,x) = x
    rw [hEq j _ hj]
    cases j with
    | none => rfl
    | some i =>
      change (r i 0 ⟨x,hj.2⟩).val = x
      have hr : r i 0 ⟨x,hj.2⟩ = ⟨x,hj.2⟩ := by
        apply (S.chart i).injective
        change (S.chart i) ((S.chart i).symm _) = _
        rw [(S.chart i).apply_symm_apply]
        apply Prod.ext
        · apply Subtype.ext
          simp [d]
        · rfl
      exact congrArg Subtype.val hr
  · intro x
    obtain ⟨j,hj⟩ := hCover (1,x)
    change H (1,x) ∈ K
    rw [hEq j _ hj]
    cases j with
    | none => exact hj.2
    | some i =>
      change (r i 1 ⟨x,hj.2⟩).val ∈ K
      apply (S.zero_iff i _).mpr
      change ((S.chart i) ((S.chart i).symm _)).1.val = 0
      rw [(S.chart i).apply_symm_apply]
      simp [d]

/-- The original closed core and the complete union with its actual open
cylindrical ends have equal homotopy type. -/
def coreHomotopyEquiv : ContinuousMap.HomotopyEquiv K X := by
  let H := (exists_closedCylinderRadialDeformation S hK).choose
  obtain ⟨hFix,hZero,hOne⟩ := (exists_closedCylinderRadialDeformation S hK).choose_spec
  let incl : C(K,X) := ⟨Subtype.val,continuous_subtype_val⟩
  let retr : C(X,K) := ⟨fun x => ⟨H (1,x),hOne x⟩,
    (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine { toFun := incl, invFun := retr, left_inv := ?_, right_inv := ?_ }
  · have he : retr.comp incl = ContinuousMap.id K := by
      apply ContinuousMap.ext
      intro x
      apply Subtype.ext
      exact hFix 1 x
    rw [he]
  · exact ⟨({ toContinuousMap := H
              map_zero_left := hZero
              map_one_left := fun _ => rfl } : (ContinuousMap.id X).Homotopy (incl.comp retr)).symm⟩

end WP.Topology.ClosedCylinderEnds
