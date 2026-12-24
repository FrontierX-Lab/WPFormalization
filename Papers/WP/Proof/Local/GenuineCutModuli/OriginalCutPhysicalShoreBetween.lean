import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutWallTransportBetween
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedTwoWallSign
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalWallFrameSign

/-! Relative physical shores of actual complete lifted walls persist
between different marked hyperbolic structures on the reference surface. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 740000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicModel.Axial Uniqueness
open WP.Geometry.HyperbolicBoundary

private theorem original_pair_frame_isotopic
    (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F) (P Q : SL(2,ℝ)) :
    IsotopicToIdentity ((Homeomorph.smul P).trans (F.trans (Homeomorph.smul Q⁻¹))) := by
  obtain ⟨iF,hI₀,hI₁,hI,hIi⟩ := hF
  obtain ⟨J,hJ₀,hJ₁,hJ,hJi⟩ := psl_smul_isotopicToIdentity ((QuotientGroup.mk P) : PSL2)
  obtain ⟨K,hK₀,hK₁,hK,hKi⟩ := psl_smul_isotopicToIdentity ((QuotientGroup.mk Q⁻¹) : PSL2)
  refine ⟨fun t => (J t).trans ((iF t).trans (K t)),?_,?_,?_,?_⟩
  · change (J 0).trans ((iF 0).trans (K 0)) = Homeomorph.refl ℍ
    rw [show J 0 = Homeomorph.refl ℍ from hJ₀,show iF 0 = Homeomorph.refl ℍ from hI₀,
      show K 0 = Homeomorph.refl ℍ from hK₀]
    rfl
  · change (J 1).trans ((iF 1).trans (K 1)) = _
    rw [show J 1 = Homeomorph.smul ((QuotientGroup.mk P) : PSL2) from hJ₁,
      show iF 1 = F from hI₁,
      show K 1 = Homeomorph.smul ((QuotientGroup.mk Q⁻¹) : PSL2) from hK₁]
    rfl
  · exact hK.comp (continuous_fst.prodMk (hI.comp (continuous_fst.prodMk hJ)))
  · exact hJi.comp (continuous_fst.prodMk (hIi.comp (continuous_fst.prodMk hKi)))

variable (Γ Λ : SurfaceGroup) {m : ℕ} (a : Fin m → PSLAxis Γ) (b : Fin m → PSLAxis Λ)
  (ha : IsSimpleCut Γ a) (hb : IsSimpleCut Λ b)
  (f : Deck Γ ≃* Deck Λ) (hf : ∀ i, (b i).deck = f (a i).deck)
  (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
  (hAct : ∀ (g : Deck Γ) (z : ℍ), F ((g : PSL2) • z) = (f g : PSL2) • F z)

include ha hb hf hF hAct in
/-- For two genuine distinct marked lifted walls, the common oriented
primitive frame carries the same strict physical shore in the two metrics. -/
theorem original_transported_wall_physical_shore
    (i j : Fin m) (d e : Deck Γ)
    (hIJ : orderedLiftedWall Γ a i d ≠ orderedLiftedWall Γ a j e)
    (P Q : SL(2,ℝ))
    (hP : (orderedLiftedWall Γ a i d).val = range (conjugateAxis P))
    (hQ : (orderedLiftedWall Λ b i (f d)).val = range (conjugateAxis Q))
    (hPP : ∀ z : ℍ, ((d*(a i).deck*d⁻¹ : Deck Γ) : PSL2) • (P • z) = P • (diagonal (a i).period • z))
    (hQQ : ∀ z : ℍ, (((f d)*(b i).deck*(f d)⁻¹ : Deck Λ) : PSL2) • (Q • z) = Q • (diagonal (b i).period • z)) :
    ∀ y ∈ (orderedLiftedWall Γ a j e).val, ∀ z ∈ (orderedLiftedWall Λ b j (f e)).val,
      0 < (P⁻¹ • y).re*(Q⁻¹ • z).re := by
  let L := orderedLiftedWall Γ a i d
  let N := orderedLiftedWall Γ a j e
  let L' := orderedLiftedWall Λ b i (f d)
  let N' := orderedLiftedWall Λ b j (f e)
  let W := originalTransportedWallEquiv Γ Λ a b ha hb f hf
  have hIJ' : L' ≠ N' := by
    intro h
    have he : W L = W N := by
      dsimp [L,N]
      rw [originalTransportedWallEquiv_ordered,originalTransportedWallEquiv_ordered]
      exact h
    exact hIJ (W.injective he)
  obtain ⟨A,hA,hAA⟩ := exists_original_lifted_wall_frame Γ a j e
  obtain ⟨B,hB,hBB⟩ := exists_original_lifted_wall_frame Λ b j (f e)
  let G : ℍ ≃ₜ ℍ := (Homeomorph.smul P).trans (F.trans (Homeomorph.smul Q⁻¹))
  have hGI : IsotopicToIdentity G := original_pair_frame_isotopic F hF P Q
  have hMap (i : Fin m) (d : Deck Γ) : f (d*(a i).deck*d⁻¹) = (f d)*(b i).deck*(f d)⁻¹ := by
    rw [map_mul,map_mul,map_inv,hf]
  have hMain (z : ℍ) : G (diagonal (a i).period • z) = diagonal (b i).period • G z := by
    change Q⁻¹ • F (P • (diagonal (a i).period • z)) = diagonal (b i).period • (Q⁻¹ • F (P • z))
    rw [← hPP,hAct,hMap]
    have h := hQQ (Q⁻¹ • F (P • z))
    have h' := congrArg (Q⁻¹ • ·) h
    simpa only [inv_smul_smul,smul_inv_smul] using h'
  have hOther (z : ℍ) : G ((P⁻¹*A) • (diagonal (a j).period • z)) =
      (Q⁻¹*B) • (diagonal (b j).period • ((Q⁻¹*B)⁻¹ • G ((P⁻¹*A) • z))) := by
    change Q⁻¹ • F (P • ((P⁻¹*A) • (diagonal (a j).period • z))) =
      (Q⁻¹*B) • (diagonal (b j).period • ((Q⁻¹*B)⁻¹ • (Q⁻¹ • F (P • ((P⁻¹*A) • z)))))
    simp only [mul_smul,smul_inv_smul,mul_inv_rev,inv_inv]
    rw [← hAA,hAct,hMap]
    have h := hBB (B⁻¹ • F (A • z))
    have h' := congrArg (Q⁻¹ • ·) h
    simpa only [smul_inv_smul] using h'
  have hOff {Ψ : SurfaceGroup} {c : Fin m → PSLAxis Ψ} (hc : IsSimpleCut Ψ c)
      (u v : LiftedWall Ψ c) (hUV : u ≠ v) (X Y : SL(2,ℝ))
      (hX : u.val = range (conjugateAxis X)) (hY : v.val = range (conjugateAxis Y)) (t : ℝ) :
      ((X⁻¹*Y) • axis t).re ≠ 0 := by
    intro hZ
    obtain ⟨s,he⟩ := (mem_range_axis_iff ((X⁻¹*Y) • axis t)).mpr hZ
    have hV : Y • axis t ∈ v.val := hY.symm ▸ mem_range_self t
    have hU : Y • axis t ∈ u.val := by
      rw [hX]
      refine ⟨s,?_⟩
      have hEq := congrArg (X • ·) he
      simpa only [conjugateAxis,mul_smul,smul_inv_smul] using hEq
    exact Set.disjoint_left.mp (native_lifted_walls_disjoint Ψ c hc hUV) hU hV
  intro y hy z hz
  obtain ⟨t,rfl⟩ := hA ▸ hy
  obtain ⟨s,rfl⟩ := hB ▸ hz
  have h := marked_original_axial_walls_shore G hGI (a i).period (b i).period (a j).period (b j).period
    (a i).period_pos (b i).period_pos.ne' (a j).period_pos (b j).period_pos.ne'
    hMain (P⁻¹*A) (Q⁻¹*B) hOther (hOff ha L N hIJ P A hP hA) (hOff hb L' N' hIJ' Q B hQ hB) t s
  rw [mul_assoc] at h
  have h' := (mul_pos_iff.mp h).resolve_right (fun hh => (b i).period_pos.not_gt hh.1) |>.2
  simpa only [mul_smul,conjugateAxis] using h'

end WP.V5.Local.CutTree
