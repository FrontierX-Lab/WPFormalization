import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedChamberPhysicalSide
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedChamberEquivariance
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalOrderedWallFrame

/-! An oriented ambient stabilizer preserves the original side of each
primitive cuff. Its primitive conjugating word is also a transport of each
incident genuine chamber. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.Geometry.HyperbolicModel.Axial

variable (Γ : SurfaceGroup) {r : ℕ} (cut : Fin r → PSLAxis Γ)
  (hSimple : IsSimpleCut Γ cut)

private theorem positiveChamber_iff_at (L : LiftedWall Γ cut) (c : Vertex Γ cut)
    (z : ℍ) (hz : z ∈ componentRegion Γ cut c) :
    positiveChamber Γ cut L c ↔ 0 < wallValue Γ cut L z := by
  refine ⟨?_,fun h => ⟨z,hz,h⟩⟩
  rintro ⟨x,hx,hx'⟩
  exact (same_wall_sign_of_component Γ cut L c hx hz).mp hx'

set_option maxHeartbeats 750000 in
-- Transport both adjacent chambers and check the deck action with the same conjugator.
include hSimple in
/-- The actual oriented stabilizer's wall transport uses the same deck
translate on both incident half-sides, with the positive primitive word. -/
theorem exists_original_oriented_cut_halfSide_transport
    (hArea : area Γ univ ≠ ⊤) (i₀ : Fin r)
    (f : MulAut (Deck Γ)) (δ : Fin r → Deck Γ)
    (hWord : ∀ i, f (cut i).deck = δ i * (cut i).deck * (δ i)⁻¹)
    (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (hAct : ∀ (g : Deck Γ) (z : ℍ), F ((g : PSL2) • z) = (f g : PSL2) • F z) :
    ∃ E : Vertex Γ cut ≃ Vertex Γ cut,
      (∀ (g : Deck Γ) (v : Vertex Γ cut), E (g • v) = f g • E v) ∧
      (∀ i (d : Deck Γ), let a := d*(cut i).deck*d⁻¹
        let g := f d*δ i*d⁻¹
        f a = g*a*g⁻¹) ∧
      ∀ (i : Fin r) (d : Deck Γ) (v : Vertex Γ cut),
        (orderedLiftedWall Γ cut i d).val ⊆ frontier (componentRegion Γ cut v) →
        E v = (f d*δ i*d⁻¹) • v := by
  let ε : Fin r → Bool := fun _ => false
  have hf : ∀ i, f (cut i).deck = δ i * (if ε i then (cut i).deck⁻¹ else (cut i).deck) * (δ i)⁻¹ :=
    fun i => hWord i
  let W := markedLiftedWallEquiv Γ cut hSimple f δ ε hf
  let hIncident := exists_incident_lifted_wall Γ cut hSimple i₀
  obtain ⟨σ,hWall⟩ := exists_original_marked_wall_sides Γ cut hSimple f δ ε hf F hF hAct
  let E := signedLiftedWallChamberEquiv Γ cut hSimple hIncident W σ hWall
  have hMark (i : Fin r) (d : Deck Γ) :
      f (d*(cut i).deck*d⁻¹) = (f d*δ i*d⁻¹)*(d*(cut i).deck*d⁻¹)*(f d*δ i*d⁻¹)⁻¹ := by
    rw [map_mul,map_mul,map_inv,hWord]
    group
  refine ⟨E,fun g v => ?_,hMark,?_⟩
  · exact signedLiftedWallChamberEquiv_equivariant_of_deck_sides Γ cut hSimple hIncident f W σ hWall
      (markedLiftedWallEquiv_moveWall Γ cut hSimple f δ ε hf)
      (exists_original_deck_wall_side_transport Γ cut hSimple) g v
  · intro i d v hv
    let a := d*(cut i).deck*d⁻¹
    let g := f d*δ i*d⁻¹
    let L := orderedLiftedWall Γ cut i d
    let L' := orderedLiftedWall Γ cut i (f d*δ i)
    have hMove : moveWall Γ cut g L = L' := by
      unfold L L'
      rw [moveWall_orderedLiftedWall]
      congr 1
      dsimp only [g]
      group
    have hWL : W L = L' := markedLiftedWallEquiv_ordered Γ cut hSimple f δ ε hf i d
    have hv' := signedLiftedWallChamberEquiv_frontier Γ cut hSimple hIncident W σ hWall v L hv
    rw [hWL] at hv'
    have hg' := moveWall_frontier Γ cut g L hv
    rw [hMove] at hg'
    obtain ⟨x,hx⟩ := componentRegion_nonempty Γ cut v
    obtain ⟨y,hy⟩ := componentRegion_nonempty Γ cut (E v)
    have hx' : (g : PSL2) • x ∈ componentRegion Γ cut (g • v) := by
      change (g : PSL2) • x ∈ componentRegion Γ cut (componentAction Γ cut g v)
      rw [componentRegion_move]
      exact mem_image_of_mem _ hx
    obtain ⟨P,hP,hPP⟩ := exists_original_lifted_wall_frame Γ cut i d
    obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective (g : PSL2)
    let Q := A*P
    have hAS (z : ℍ) : A • z = (g : PSL2) • z := by
      change (QuotientGroup.mk A : PSL2) • z = _
      rw [hA]
    have hQ : L'.val = range (conjugateAxis Q) := by
      rw [← hMove]
      change (fun z : ℍ => (g : PSL2) • z) '' L.val = range (conjugateAxis Q)
      rw [hP,← Set.range_comp]
      congr 1
      funext t
      change (g : PSL2) • (P • axis t) = (A*P) • axis t
      rw [mul_smul,hAS]
    have hQQ (z : ℍ) :
        (((f d*δ i)*(cut i).deck*(f d*δ i)⁻¹ : Deck Γ) : PSL2) • (Q • z) =
          Q • (diagonal (cut i).period • z) := by
      have hG : (f d*δ i)*(cut i).deck*(f d*δ i)⁻¹ = g*a*g⁻¹ := by
        dsimp only [a,g]
        group
      rw [hG]
      simp only [Q,mul_smul,hAS,Subgroup.coe_mul,Subgroup.coe_inv,inv_smul_smul]
      exact congrArg (fun w : ℍ => (g : PSL2) • w) (hPP z)
    have hSign := original_marked_chamber_physical_side Γ cut hSimple hArea i₀ f δ ε hf F hF hAct
      σ hWall i d P Q hP hQ hPP hQQ v x hx y hy
    have hSame : 0 < (P⁻¹ • x).re*(Q⁻¹ • y).re := by
      simpa only [ε,Bool.false_eq_true,ite_false,one_mul] using hSign
    have hQx : Q⁻¹ • ((g : PSL2) • x) = P⁻¹ • x := by
      rw [← hAS]
      change (A*P)⁻¹ • (A • x) = P⁻¹ • x
      rw [mul_inv_rev,mul_smul,inv_smul_smul]
    obtain ⟨e,he,hValue⟩ := exists_wallValue_frame_sign Γ cut hSimple L' Q hQ
    have hh : 0 < wallValue Γ cut L' y ↔ 0 < wallValue Γ cut L' ((g : PSL2) • x) := by
      rw [hValue,hValue,hQx]
      rcases mul_pos_iff.mp hSame with ⟨hx₀,hy₀⟩ | ⟨hx₀,hy₀⟩ <;>
        rcases he with h | h <;> simp [h,hx₀,hy₀,hx₀.not_gt,hy₀.not_gt]
    by_contra hn
    apply positiveChamber_ne_of_common_wall Γ cut hSimple L' hn hv' hg'
    exact (positiveChamber_iff_at Γ cut L' (E v) y hy).trans
      (hh.trans (positiveChamber_iff_at Γ cut L' (g • v) ((g : PSL2) • x) hx').symm)

end WP.V5.Local.CutTree
