import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RetainedActualPants
import Papers.WP.Proof.Geometry.ActualFiniteCutFullBoundary
import Papers.WP.Proof.Local.WeilPetersson.ReferencePants
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! The genuine open component of an actual three-ended zero-genus
chamber with a physical cuff has the exact pants interior topology. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.External.PantsCluster WP.V5.Local.FN WP.V5.BoundaryRelabelProposal
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain FiniteCut.OriginalBD

private def twoPointAffine (a b : ℂ) (h : a ≠ b) : ℂ ≃ₜ ℂ where
  toFun z := (z - a) / (b - a)
  invFun z := z * (b - a) + a
  left_inv z := by
    have hba : b - a ≠ 0 := sub_ne_zero.mpr h.symm
    dsimp
    rw [div_mul_cancel₀ _ hba,sub_add_cancel]
  right_inv z := by
    have hba : b - a ≠ 0 := sub_ne_zero.mpr h.symm
    dsimp
    rw [add_sub_cancel_right,mul_div_cancel_right₀ _ hba]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The strictly open locus of the actual twice-punctured disk is the
original pants reference interior. -/
def twicePuncturedOpenDiskHomeomorph :
    {z : TwicePuncturedDisk // ‖z.val‖ < 1} ≃ₜ PantsInterior := by
  let p : Metric.ball (0 : ℂ) 1 := ⟨(1/2 : ℂ),by rw [mem_ball_zero_iff]; norm_num⟩
  let q : Metric.ball (0 : ℂ) 1 := ⟨-(1/2 : ℂ),by rw [mem_ball_zero_iff]; norm_num⟩
  let H : ℂ ≃ₜ Metric.ball (0 : ℂ) 1 := Homeomorph.unitBall
  let a := H.symm p
  let b := H.symm q
  have hab : a ≠ b := by
    intro h
    have h' : p = q := H.symm.injective h
    have h'' : (1/2 : ℂ) = -(1/2 : ℂ) := congrArg Subtype.val h'
    norm_num at h''
  let E := twoPointAffine a b hab
  have h0 : E a = 0 := by
    change (a-a)/(b-a)=0
    simp
  have h1 : E b = 1 := by
    change (b-a)/(b-a)=1
    exact div_self (sub_ne_zero.mpr hab.symm)
  let A : {z : TwicePuncturedDisk // ‖z.val‖ < 1} ≃ₜ
      {z : Metric.ball (0 : ℂ) 1 // z ≠ p ∧ z ≠ q} :=
    { toFun := fun z => ⟨⟨z.val.val,mem_ball_zero_iff.mpr z.property⟩,
        fun h => z.val.property.2.1 (congrArg Subtype.val h),
        fun h => z.val.property.2.2 (congrArg Subtype.val h)⟩
      invFun := fun z => ⟨⟨z.val.val,(mem_ball_zero_iff.mp z.val.property).le,
        fun h => z.property.1 (Subtype.ext h),fun h => z.property.2 (Subtype.ext h)⟩,
        mem_ball_zero_iff.mp z.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let B : {z : Metric.ball (0 : ℂ) 1 // z ≠ p ∧ z ≠ q} ≃ₜ {z : ℂ // z ≠ a ∧ z ≠ b} :=
    H.symm.subtype (fun z => and_congr (not_congr H.symm.injective.eq_iff.symm)
      (not_congr H.symm.injective.eq_iff.symm))
  let C : {z : ℂ // z ≠ a ∧ z ≠ b} ≃ₜ PantsInterior :=
    E.subtype (fun z => by
      rw [← h0,← h1]
      exact and_congr (not_congr (E.injective.eq_iff (a := z) (b := a))).symm
        (not_congr (E.injective.eq_iff (a := z) (b := b))).symm)
  exact A.trans (B.trans C)

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
  (hf : OrbitSurface.area Δ univ ≠ ⊤)
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "S" => ConvexDomain.boundary Γ C
local notation "B" => borderedGeometry Δ F z hz hf hs hd

/-- A true open chamber with genus zero and three actual ends has the
standard open pants chart as soon as it has a physical boundary. -/
theorem actual_chamber_pants_interior (hG : (B).genus = 0) (hB : (B).cusps + (B).boundaries = 3)
    (v : ConnectedComponents S) :
    Nonempty (ambientComponentImage Δ F z ≃ₜ PantsInterior) := by
  obtain ⟨e,hE⟩ := actual_retained_cut_pants_disk Δ F z hz hf hs hd hG hB v
  let J : {p : actualRetainedPantsSet Δ F z v // p.val ∉ S} ≃ₜ
      {p : Space Γ C // p ∉ S} :=
    { toFun := fun p => ⟨p.val.val,p.property⟩
      invFun := fun p => ⟨⟨p.val,fun h => (p.property h).elim⟩,p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let A : {p : actualRetainedPantsSet Δ F z v // p.val ∉ S} ≃ₜ
      {q : TwicePuncturedDisk // ‖q.val‖ < 1} := e.subtype (fun p => by
    have h := not_congr (hE p)
    exact h.trans ⟨lt_of_le_of_ne (e p).property.1,ne_of_lt⟩)
  let B₀ := imageDomain Γ C
  let K : {p : Space Γ C // p ∉ S} ≃ₜ ↥(interior B₀) :=
    { toFun := fun p => ⟨p.val.val,(mem_interior_iff_notMem_frontier p.val.property).mpr p.property⟩
      invFun := fun p => ⟨⟨p.val,interior_subset p.property⟩,
        (mem_interior_iff_notMem_frontier (interior_subset p.property)).mp p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hI : interior B₀ = OrbitSurface.projection Γ '' interior C := by
    rw [←preimage_interior Γ C (pieceDomain_invariant Δ F z)]
    exact (image_preimage_eq _ (OrbitSurface.projection_surjective Γ)).symm
  exact ⟨(interiorComponentOrbitHomeomorph Δ F z hz).symm.trans
    (((Homeomorph.setCongr hI).symm.trans K.symm).trans
      (J.symm.trans (A.trans twicePuncturedOpenDiskHomeomorph)))⟩

end WP.V5.GenuineChildCut
