import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginAxialPeriodClosingPair
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginAxialBaseWallEnumeration

/-! Every true developed tile has its exact two finite boundary times in
the periodic physical cuff itinerary, including the closing deck seam. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC

private theorem boundary_of_two_open_contact_intervals
    {X : Type*} [TopologicalSpace X] (f : ℝ → X) (hf : Continuous f)
    {a b c : ℝ} (hab : a < b) (hbc : b < c) {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hL : ∀ r ∈ Ioo a b, f r ∈ U) (hR : ∀ r ∈ Ioo b c, f r ∈ V) :
    f b ∉ U ∧ f b ∉ V := by
  have hR' : Ioo b c ⊆ f ⁻¹' Uᶜ := fun r h hr => disjoint_left.mp hUV hr (hR r h)
  have hL' : Ioo a b ⊆ f ⁻¹' Vᶜ := fun r h hr => disjoint_left.mp hUV (hL r h) hr
  have h₀ := closure_minimal hR' (hU.isClosed_compl.preimage hf)
  have h₁ := closure_minimal hL' (hV.isClosed_compl.preimage hf)
  rw [closure_Ioo hbc.ne] at h₀
  rw [closure_Ioo hab.ne] at h₁
  exact ⟨h₀ ⟨le_rfl,hbc.le⟩,h₁ ⟨hab.le,le_rfl⟩⟩

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "Cell" => ActualOriginLiftedFanCell S i

/-- Both endpoints of every actual consecutive contact interval lie on
the boundary of its tile. The final endpoint is compared to the true
periodic translate of the first interval, without adding a new side. -/
theorem actual_origin_fn_axial_itinerary_contact_boundary
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    {N : ℕ} (p : Fin (N + 2) → ℝ) (t : Fin (N + 1) → Cell)
    (hMono : StrictMono p)
    (hPeriod : p (Fin.last (N + 1)) = p 0 + translationLength (γ : SL(2, ℝ)))
    (hIn : ∀ j : Fin (N + 1), ∀ r ∈ Ioo (p j.castSucc) (p j.succ),
      klein (conjugator (γ : SL(2, ℝ)) hγ • axis r) ∈
        interior (actualOriginLiftedFanTriangle S i (t j)))
    (hStep : ∀ j : Fin N, ActualOriginLiftedFanStep S i (t j.castSucc) (t j.succ))
    (hClose : ActualOriginLiftedFanStep S i (t (Fin.last N)) ((t 0).1,γ*(t 0).2)) :
    let B := conjugator (γ : SL(2, ℝ)) hγ
    ∀ j : Fin (N + 1),
      klein (B • axis (p j.castSucc)) ∉ interior (actualOriginLiftedFanTriangle S i (t j)) ∧
      klein (B • axis (p j.succ)) ∉ interior (actualOriginLiftedFanTriangle S i (t j)) := by
  intro B
  let f (r : ℝ) := klein (B • axis r)
  let L := translationLength (γ : SL(2, ℝ))
  let U (v : Cell) := interior (actualOriginLiftedFanTriangle S i v)
  have hf : Continuous f := continuous_klein.comp
    ((isometry_smul ℍ B).continuous.comp isometry_axis.continuous)
  have hLt (j : Fin (N + 1)) : p j.castSucc < p j.succ :=
    hMono (show j.castSucc < j.succ by simp [Fin.lt_def])
  have hAt (j : Fin N) : f (p j.castSucc.succ) ∉ U (t j.castSucc) ∧
      f (p j.succ.castSucc) ∉ U (t j.succ) := by
    have hEq : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
    rw [hEq]
    apply boundary_of_two_open_contact_intervals f hf (hLt j.castSucc)
      (hEq ▸ hLt j.succ) isOpen_interior isOpen_interior
      (actual_origin_lifted_fan_interiors_pairwise S i (hStep j).1)
    · exact hIn j.castSucc
    · exact hEq ▸ hIn j.succ
  have hStart : (0 : Fin (N + 1)).castSucc = (0 : Fin (N + 2)) := rfl
  have hEnd : (Fin.last N).succ = Fin.last (N + 1) := rfl
  have hMove (r : ℝ) : f r ∈ U (t 0) ↔ f (r+L) ∈ U ((t 0).1,γ*(t 0).2) := by
    have he := actual_origin_axial_tile_zpow_period_shift_iff S i γ hγ 1 (t 0) r
    simpa only [f,B,U,L,Int.cast_one,one_mul,zpow_one] using he
  have hTail : f (p (Fin.last N).succ) ∉ U (t (Fin.last N)) ∧
      f (p (Fin.last N).succ) ∉ U ((t 0).1,γ*(t 0).2) := by
    have he : p (Fin.last N).succ = p 0 + L := hPeriod
    have hAfter : p (Fin.last N).succ < p (0 : Fin (N + 1)).succ + L := by
      rw [he]
      exact add_lt_add_left (hStart ▸ hLt 0) L
    apply boundary_of_two_open_contact_intervals f hf (hLt (Fin.last N)) hAfter
      isOpen_interior isOpen_interior (actual_origin_lifted_fan_interiors_pairwise S i hClose.1)
    · exact hIn _
    · intro r hr
      have hr' : r-L ∈ Ioo (p (0 : Fin (N + 1)).castSucc) (p (0 : Fin (N + 1)).succ) := by
        rw [hStart]
        exact ⟨lt_sub_iff_add_lt.mpr (he ▸ hr.1),sub_lt_iff_lt_add.mpr hr.2⟩
      have h := (hMove (r - L)).mp (hIn 0 _ hr')
      rwa [sub_add_cancel] at h
  have hFirst : f (p (0 : Fin (N + 1)).castSucc) ∉ U (t 0) := by
    rw [hStart,hMove (p 0)]
    exact hPeriod ▸ hTail.2
  intro j
  constructor
  · induction j using Fin.cases with
    | zero => exact hFirst
    | succ k => exact (hAt k).2
  · induction j using Fin.lastCases with
    | last => exact hTail.1
    | cast k => exact (hAt k).1

end WP.V5.Brownian.BC
