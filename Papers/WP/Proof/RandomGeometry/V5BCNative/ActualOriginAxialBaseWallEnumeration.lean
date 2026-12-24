import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginAxialBaseWallContacts
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginAxialTileItinerarySupport
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginAxialPeriodClosingPair

/-! The finite period strip enumerates every actual lifted cuff incidence
against every untranslated quotient triangle exactly once. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CutTree
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification WP.Geometry.HyperbolicGaussBonnet

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "F" => S.lift.equivalence
local notation "Cell" => ActualOriginLiftedFanCell S i
local notation "C[" a "]" => (fun _ : Fin 1 => a)

/-- Each original quotient triangle and each true lifted cuff crossing
its interior are enumerated by one physical tile in an original cuff
period. The equivalence retains the literal physical labels. -/
theorem actual_origin_axial_base_wall_contacts_enumerated_by_period
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤)
    (a : PSLAxis Δ) (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hWord : (F) γ = a.deck) :
    let B := conjugator (γ : SL(2, ℝ)) hγ
    let L := translationLength (γ : SL(2, ℝ))
    ∃ (r : ℝ) (N : ℕ) (p : Fin (N + 2) → ℝ) (t : Fin (N + 1) → Cell)
      (e : Fin (N + 1) ≃ ActualOriginAxialBaseWallContacts S i a),
      StrictMono p ∧ p 0 = r ∧ p (Fin.last (N + 1)) = r + L ∧
      (∀ j, (e j).val = ((t j).1,orderedLiftedWall Δ C[a] 0 ((F) (t j).2⁻¹))) ∧
      (∀ j : Fin (N + 1), ∀ w ∈ Ioo (p j.castSucc) (p j.succ),
        klein (B • axis w) ∈ interior (actualOriginLiftedFanTriangle S i (t j))) ∧
      (∀ j : Fin N, ActualOriginLiftedFanStep S i (t j.castSucc) (t j.succ)) ∧
      ActualOriginLiftedFanStep S i (t (Fin.last N)) ((t 0).1,γ * (t 0).2) := by
  intro B L
  obtain ⟨r,s,hSide,_⟩ := actual_origin_hyperbolic_period_starts_on_side S i hf γ hγ
  obtain ⟨N,p,t,hMono,hP₀,hP₁,hInj,_,hInside,hSupport,hSteps⟩ :=
    actual_origin_axial_period_itinerary_exact_tile_support S i hf γ hγ r
  have hEvery (j : Fin (N + 1)) :
      ∃ w ∈ Ioo r (r + L), klein (B • axis w) ∈
        interior (actualOriginLiftedFanTriangle S i (t j)) :=
    (hSupport (t j)).mp ⟨j,rfl⟩
  let E (j : Fin (N + 1)) : ActualOriginAxialBaseWallContacts S i a :=
    ⟨((t j).1,orderedLiftedWall Δ C[a] 0 ((F) (t j).2⁻¹)),
      (actual_origin_axial_tile_contact_iff_base_wall S i a γ hγ hWord (t j)).mp
        (by obtain ⟨w,_,hw⟩ := hEvery j; exact ⟨w,hw⟩)⟩
  have hInjective : Function.Injective E := by
    intro j k he
    have hBase : (t j).1 = (t k).1 := congrArg (fun q => q.val.1) he
    have hWall := congrArg (fun q => q.val.2) he
    change orderedLiftedWall Δ C[a] 0 ((F) (t j).2⁻¹) =
      orderedLiftedWall Δ C[a] 0 ((F) (t k).2⁻¹) at hWall
    obtain ⟨m,hM⟩ := (actual_origin_axial_inverse_deck_wall_eq_iff S a γ hWord
      (t j).2 (t k).2).mp hWall
    have hT : ((t j).1,γ^m*(t j).2) = t k := Prod.ext hBase hM.symm
    have hNonempty : ∃ w, klein (B • axis w) ∈
        interior (actualOriginLiftedFanTriangle S i (t j)) := by
      obtain ⟨w,_,hw⟩ := hEvery j
      exact ⟨w,hw⟩
    have hUnique := actual_origin_axial_tile_unique_deck_period_representative S i γ hγ
      r s hSide (t j) hNonempty
    have hm : m = 0 := by
      apply hUnique.unique
      · rw [hT]
        exact hEvery k
      · simpa only [zpow_zero,one_mul,Prod.eta] using hEvery j
    rw [hm,zpow_zero,one_mul,Prod.eta] at hT
    exact hInj hT
  have hSurjective : Function.Surjective E := by
    rintro ⟨⟨b,W⟩,hW⟩
    obtain ⟨j,d,hd⟩ := W.property
    have hW' : W = orderedLiftedWall Δ C[a] 0 d := Subtype.ext (by
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact hd)
    let g := (F).symm d⁻¹
    have hg : (F) g⁻¹ = d := by simp [g]
    let z : Cell := (b,g)
    have hContact : ∃ w, klein (B • axis w) ∈ interior (actualOriginLiftedFanTriangle S i z) := by
      apply (actual_origin_axial_tile_contact_iff_base_wall S i a γ hγ hWord z).mpr
      change ∃ x ∈ (orderedLiftedWall Δ C[a] 0 ((F) g⁻¹)).val,
        klein x ∈ interior (actualOriginLiftedFanTriangle S i (b,1))
      rw [hg,←hW']
      exact hW
    obtain ⟨m,hm,_⟩ := actual_origin_axial_tile_unique_deck_period_representative S i γ hγ
      r s hSide z hContact
    obtain ⟨k,hk⟩ := (hSupport (b,γ^m*g)).mpr hm
    refine ⟨k,Subtype.ext ?_⟩
    change ((t k).1,orderedLiftedWall Δ C[a] 0 ((F) (t k).2⁻¹)) = (b,W)
    rw [hk,hW']
    refine Prod.ext ?_ ?_
    · rfl
    · change orderedLiftedWall Δ C[a] 0 ((F) (γ^m*g)⁻¹) = orderedLiftedWall Δ C[a] 0 d
      rw [←hg]
      exact ((actual_origin_axial_inverse_deck_wall_eq_iff S a γ hWord
        g (γ^m*g)).mpr ⟨m,rfl⟩).symm
  let e := Equiv.ofBijective E ⟨hInjective,hSurjective⟩
  exact ⟨r,N,p,t,e,hMono,hP₀,hP₁,fun _ => rfl,hInside,hSteps,
    actual_origin_axial_period_closing_step S i γ hγ r s hSide p t hMono hP₀ hP₁ hInside⟩

/-- The actual sum over all original quotient-tile / lifted-cuff contacts
is the ordered sum along the true finite primitive cuff period. -/
theorem actual_origin_axial_base_wall_sum_by_period
    (a : PSLAxis Δ) {N : ℕ} (e : Fin N ≃ ActualOriginAxialBaseWallContacts S i a)
    [Fintype (ActualOriginQuotientFanCell S i)] [DecidableEq (ActualOriginQuotientFanCell S i)]
    [Fintype (ActualOriginAxialBaseWallContacts S i a)]
    (w : ActualOriginAxialBaseWallContacts S i a → ℝ) :
    (∑ t : ActualOriginQuotientFanCell S i,
        ∑ c ∈ Finset.univ.filter (fun c : ActualOriginAxialBaseWallContacts S i a => c.val.1 = t),
          w c) = ∑ j, w (e j) := by
  have hF := Finset.sum_fiberwise (Finset.univ : Finset (ActualOriginAxialBaseWallContacts S i a))
    (fun c => c.val.1) w
  rw [hF]
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

end WP.V5.Brownian.BC
