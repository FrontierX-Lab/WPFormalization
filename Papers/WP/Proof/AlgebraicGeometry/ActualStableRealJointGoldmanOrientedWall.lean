import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedChamberPhysicalSide
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualStraightenedCuffGroups

/-! Oriented single cuts retain the same named shores under straightening. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Shore

open WP WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.Statements WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open WP.V5.Local.CutTree
open WP.Geometry.HyperbolicModel.Axial Uniqueness
open WP.Geometry.HyperbolicModel.FiniteCut (same_strict_sign)

variable (Γ : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Γ) (hs : IsSimpleCut Γ cut)

include hs in
private theorem positiveOtherWall_iff_at_point {L M : LiftedWall Γ cut} (hLM : L ≠ M)
    (x : ℍ) (hx : x ∈ M.val) : positiveOtherWall Γ cut L M ↔ 0 < wallValue Γ cut L x := by
  refine ⟨?_,fun h => ⟨x,hx,h⟩⟩
  rintro ⟨y,hy,hPos⟩
  obtain ⟨a,ha,hA⟩ := native_lifted_wall_isLine Γ cut M
  have hConn : IsPreconnected M.val := hA ▸ isPreconnected_range ha.continuous
  have hN (z : ℍ) (hz : z ∈ M.val) : wallValue Γ cut L z ≠ 0 := fun he =>
    Set.disjoint_left.mp (native_lifted_walls_disjoint Γ cut hs hLM)
      ((wallValue_eq_zero_iff Γ cut L z).mp he) hz
  have h := same_strict_sign hConn _ (wallValue_continuous Γ cut L).continuousOn hN y x hy hx
  exact (h.resolve_right (fun he => he.1.not_gt hPos)).2

private theorem positiveChamber_iff_at_point (L : LiftedWall Γ cut) (c : Vertex Γ cut)
    (x : ℍ) (hx : x ∈ CutTree.componentRegion Γ cut c) : positiveChamber Γ cut L c ↔ 0 <
      wallValue Γ cut L x := by
  refine ⟨?_,fun h => ⟨x,hx,h⟩⟩
  rintro ⟨y,hy,hh⟩
  exact (same_wall_sign_of_component Γ cut L c hy hx).mp hh

set_option maxHeartbeats 750000 in
-- Compare the affine signs at one off-axis wall and at the two chamber points.
theorem straightened_sign
    (b : Fin m → PSLAxis Γ) (hb : IsSimpleCut Γ b)
    (hArea : area Γ univ ≠ ⊤) (i₀ : Fin m) (f : MulAut (Deck Γ))
    (hf : ∀ i, (b i).deck = f (cut i).deck)
    (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (hAct : ∀ (g : Deck Γ) (z : ℍ), F ((g : PSL2) • z) = (f g : PSL2) • F z)
    (σ : LiftedWall Γ cut → Bool)
    (hW : ∀ L M : LiftedWall Γ cut, L ≠ M →
      (positiveOtherWall Γ b (originalTransportedWallEquiv Γ Γ cut b hs hb f hf L)
          (originalTransportedWallEquiv Γ Γ cut b hs hb f hf M) ↔
        if σ L then ¬ positiveOtherWall Γ cut L M else positiveOtherWall Γ cut L M))
    (P Q : SL(2,ℝ))
    (hP : (orderedLiftedWall Γ cut i₀ 1).val = range (conjugateAxis P))
    (hQ : (orderedLiftedWall Γ b i₀ 1).val = range (conjugateAxis Q))
    (hPP : ∀ z : ℍ, ((cut i₀).deck : PSL2) • (P • z) = P • (diagonal (cut i₀).period • z))
    (hQQ : ∀ z : ℍ, ((b i₀).deck : PSL2) • (Q • z) = Q • (diagonal (b i₀).period • z))
    (c : Vertex Γ cut) (x : ℍ) (hx : x ∈ CutTree.componentRegion Γ cut c)
    (y : ℍ) (hy : y ∈ CutTree.componentRegion Γ b (originalTransportedChamberEquiv Γ Γ
      cut b hs hb i₀ (originalTransportedWallEquiv Γ Γ cut b hs hb f hf) σ hW c))
    (hx' : (P⁻¹ • x).re < 0) (hy' : 0 < (Q⁻¹ • y).re) : False := by
  let L := orderedLiftedWall Γ cut i₀ 1
  let W := originalTransportedWallEquiv Γ Γ cut b hs hb f hf
  let E := originalTransportedChamberEquiv Γ Γ cut b hs hb i₀ W σ hW
  have hWL : W L = orderedLiftedWall Γ b i₀ 1 := by
    dsimp only [W,L]
    rw [originalTransportedWallEquiv_ordered,map_one]
  obtain ⟨M,hLM⟩ := exists_other_original_lifted_wall Γ cut hArea L
  obtain ⟨j,e,hM⟩ := M.property
  have hNamed : orderedLiftedWall Γ cut j e = M := Subtype.ext hM.symm
  subst M
  let M := orderedLiftedWall Γ cut j e
  have hWM : W M = orderedLiftedWall Γ b j (f e) :=
    originalTransportedWallEquiv_ordered Γ Γ cut b hs hb f hf j e
  obtain ⟨a,ha,hA⟩ := exists_wallValue_frame_sign Γ cut hs L P hP
  obtain ⟨d,hd,hB⟩ := exists_wallValue_frame_sign Γ b hb (W L) Q (hWL.symm ▸ hQ)
  obtain ⟨u,hu⟩ : M.val.Nonempty := ⟨(e : PSL2) • (cut j).axis 0,mem_image_of_mem _
    (mem_range_self 0)⟩
  obtain ⟨v,hv⟩ : (W M).val.Nonempty := hWM.symm ▸ (show (orderedLiftedWall Γ b j (f
    e)).val.Nonempty from
    ⟨(f e : PSL2) • (b j).axis 0,mem_image_of_mem _ (mem_range_self 0)⟩)
  have hPair := original_transported_wall_physical_shore Γ Γ cut b hs hb f hf F hF hAct
    i₀ j 1 e hLM P Q hP (by rw [map_one]; exact hQ)
    (by simpa using hPP) (by simpa using hQQ) u hu v (hWM ▸ hv)
  have hAtWall := hW L M hLM
  rw [positiveOtherWall_iff_at_point Γ b hb (fun h => hLM (W.injective h)) v hv,
    positiveOtherWall_iff_at_point Γ cut hs hLM u hu,hA,hB] at hAtWall
  have hAtChamber := originalTransportedChamberEquiv_positive Γ Γ cut b hs hb i₀ W σ hW c L
  rw [positiveChamber_iff_at_point Γ b (W L) (E c) y hy,
    positiveChamber_iff_at_point Γ cut L c x hx,hA,hB] at hAtChamber
  rcases mul_pos_iff.mp hPair with ⟨hu',hv'⟩|⟨hu',hv'⟩ <;>
    rcases ha with rfl|rfl <;> rcases hd with rfl|rfl <;> cases he : σ L <;>
    simp [he,hx',hy',hu',hv',hx'.not_gt,hy'.not_gt,hu'.not_gt,hv'.not_gt] at hAtWall hAtChamber

end Physical.Holonomy.Goldman.Periods.Shore
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
