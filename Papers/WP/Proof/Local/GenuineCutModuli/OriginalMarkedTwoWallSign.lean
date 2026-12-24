import Papers.WP.Proof.Local.GenuineCutModuli.OriginalOrderedWallFrame
import Papers.WP.Proof.Local.GenuineCutModuli.ActualMarkedAxialShoreReversal
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.PSLMarkingIsotopy

/-! Two distinct actual ordered lifts have the correct physical shore
relation under the original marked deck action, even if it bends the walls. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicModel.Axial Uniqueness WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicBoundary

private theorem actual_marking_isotopy_trans {f g : ℍ ≃ₜ ℍ}
    (hf : IsotopicToIdentity f) (hg : IsotopicToIdentity g) : IsotopicToIdentity (f.trans g) := by
  obtain ⟨F,hF₀,hF₁,hF,hFi⟩ := hf
  obtain ⟨G,hG₀,hG₁,hG,hGi⟩ := hg
  refine ⟨fun t => (F t).trans (G t),?_,?_,?_,?_⟩
  · change (F 0).trans (G 0) = _
    rw [show F 0 = Homeomorph.refl ℍ from hF₀,show G 0 = Homeomorph.refl ℍ from hG₀]
    rfl
  · change (F 1).trans (G 1) = _
    rw [show F 1 = f from hF₁,show G 1 = g from hG₁]
  · exact hG.comp (continuous_fst.prodMk hF)
  · exact hFi.comp (continuous_fst.prodMk hGi)

private theorem signedPSL_frame_step (a : PSL2) (P : SL(2,ℝ)) (L : ℝ)
    (hP : ∀ z : ℍ, a • (P • z) = P • (diagonal L • z)) (b : Bool) (z : ℍ) :
    (if b then a⁻¹ else a) • (P • z) = P • (diagonal (if b then -L else L) • z) := by
  cases b
  · exact hP z
  · change a⁻¹ • (P • z) = P • (diagonal (-L) • z)
    apply (isometry_smul ℍ a).injective
    change a • (a⁻¹ • (P • z)) = a • (P • (diagonal (-L) • z))
    rw [smul_inv_smul,hP,← diagonal_inv,smul_inv_smul]

private theorem marked_conjugate_primitive (Γ : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Γ)
    (f : MulAut (Deck Γ)) (δ : Fin m → Deck Γ) (ε : Fin m → Bool)
    (hf : ∀ i, f (cut i).deck = δ i * (if ε i then (cut i).deck⁻¹ else (cut i).deck) * (δ i)⁻¹)
    (i : Fin m) (d : Deck Γ) :
    f (d*(cut i).deck*d⁻¹) = if ε i then ((f d*δ i)*(cut i).deck*(f d*δ i)⁻¹)⁻¹
      else (f d*δ i)*(cut i).deck*(f d*δ i)⁻¹ := by
  rw [map_mul,map_mul,map_inv,hf]
  cases ε i <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> group

/-- The signed primitive transport fixes the strict relative side of every
second actual distinct lifted wall, in the two literal physical frames of
the primary wall. -/
theorem original_marked_two_lifted_walls_sign (Γ : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Γ)
    (hs : IsSimpleCut Γ cut) (f : MulAut (Deck Γ)) (δ : Fin m → Deck Γ) (ε : Fin m → Bool)
    (hf : ∀ i, f (cut i).deck = δ i * (if ε i then (cut i).deck⁻¹ else (cut i).deck) * (δ i)⁻¹)
    (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (hAct : ∀ (g : Deck Γ) (z : ℍ), F ((g : PSL2) • z) = (f g : PSL2) • F z)
    (i j : Fin m) (d e : Deck Γ)
    (hIJ : orderedLiftedWall Γ cut i d ≠ orderedLiftedWall Γ cut j e)
    (P Q : SL(2,ℝ))
    (hP : (orderedLiftedWall Γ cut i d).val = range (conjugateAxis P))
    (hQ : (orderedLiftedWall Γ cut i (f d*δ i)).val = range (conjugateAxis Q))
    (hPP : ∀ z : ℍ, ((d*(cut i).deck*d⁻¹ : Deck Γ) : PSL2) • (P • z) = P • (diagonal (cut i).period • z))
    (hQQ : ∀ z : ℍ, (((f d*δ i)*(cut i).deck*(f d*δ i)⁻¹ : Deck Γ) : PSL2) • (Q • z) =
      Q • (diagonal (cut i).period • z)) :
    ∀ y ∈ (orderedLiftedWall Γ cut j e).val,
      ∀ z ∈ (orderedLiftedWall Γ cut j (f e*δ j)).val,
        0 < (if ε i then (-1 : ℝ) else 1)*(P⁻¹ • y).re*(Q⁻¹ • z).re := by
  let L := orderedLiftedWall Γ cut i d
  let N := orderedLiftedWall Γ cut j e
  let L' := orderedLiftedWall Γ cut i (f d*δ i)
  let N' := orderedLiftedWall Γ cut j (f e*δ j)
  have hIJ' : L' ≠ N' := by
    intro h
    have he : markedLiftedWallEquiv Γ cut hs f δ ε hf L = markedLiftedWallEquiv Γ cut hs f δ ε hf N := by
      dsimp [L,N]
      rw [markedLiftedWallEquiv_ordered,markedLiftedWallEquiv_ordered]
      exact h
    exact hIJ ((markedLiftedWallEquiv Γ cut hs f δ ε hf).injective he)
  obtain ⟨A,hA,hAA⟩ := exists_original_lifted_wall_frame Γ cut j e
  obtain ⟨B,hB,hBB⟩ := exists_original_lifted_wall_frame Γ cut j (f e*δ j)
  let G : ℍ ≃ₜ ℍ := (Homeomorph.smul P).trans (F.trans (Homeomorph.smul Q⁻¹))
  have hGI : IsotopicToIdentity G := actual_marking_isotopy_trans
    (show IsotopicToIdentity (Homeomorph.smul P : ℍ ≃ₜ ℍ) from psl_smul_isotopicToIdentity (QuotientGroup.mk P))
    (actual_marking_isotopy_trans hF
      (show IsotopicToIdentity (Homeomorph.smul Q⁻¹ : ℍ ≃ₜ ℍ) from psl_smul_isotopicToIdentity (QuotientGroup.mk Q⁻¹)))
  let l := (cut i).period
  let k := (cut j).period
  let l' := if ε i then -l else l
  let k' := if ε j then -k else k
  have hl' : l' ≠ 0 := by cases h : ε i <;> simp [l',l,h,(cut i).period_pos.ne']
  have hk' : k' ≠ 0 := by cases h : ε j <;> simp [k',k,h,(cut j).period_pos.ne']
  have hMain (z : ℍ) : G (diagonal l • z) = diagonal l' • G z := by
    change Q⁻¹ • F (P • (diagonal l • z)) = diagonal l' • (Q⁻¹ • F (P • z))
    rw [← hPP,hAct,marked_conjugate_primitive Γ cut f δ ε hf]
    rw [show F (P • z) = Q • (Q⁻¹ • F (P • z)) from (smul_inv_smul Q _).symm]
    have h := signedPSL_frame_step (((f d*δ i)*(cut i).deck*(f d*δ i)⁻¹ : Deck Γ) : PSL2) Q l hQQ (ε i)
      (Q⁻¹ • F (P • z))
    cases hi : ε i <;> simpa [hi,l',l,inv_smul_smul,smul_inv_smul] using congrArg (Q⁻¹ • ·) h
  have hOther (z : ℍ) : G ((P⁻¹*A) • (diagonal k • z)) =
      (Q⁻¹*B) • (diagonal k' • ((Q⁻¹*B)⁻¹ • G ((P⁻¹*A) • z))) := by
    change Q⁻¹ • F (P • ((P⁻¹*A) • (diagonal k • z))) =
      (Q⁻¹*B) • (diagonal k' • ((Q⁻¹*B)⁻¹ • (Q⁻¹ • F (P • ((P⁻¹*A) • z)))))
    simp only [mul_smul,smul_inv_smul,mul_inv_rev,inv_inv]
    rw [← hAA,hAct,marked_conjugate_primitive Γ cut f δ ε hf]
    rw [show F (A • z) = B • (B⁻¹ • F (A • z)) from (smul_inv_smul B _).symm]
    have h := signedPSL_frame_step (((f e*δ j)*(cut j).deck*(f e*δ j)⁻¹ : Deck Γ) : PSL2) B k hBB (ε j)
      (B⁻¹ • F (A • z))
    cases hj : ε j <;> simpa [hj,k',k,inv_smul_smul,smul_inv_smul] using congrArg (Q⁻¹ • ·) h
  have hOff (u v : LiftedWall Γ cut) (hUV : u ≠ v) (X Y : SL(2,ℝ))
      (hX : u.val = range (conjugateAxis X)) (hY : v.val = range (conjugateAxis Y)) (t : ℝ) :
      ((X⁻¹*Y) • axis t).re ≠ 0 := by
    intro hZ
    have hz : (X⁻¹*Y) • axis t ∈ range axis := (Uniqueness.mem_range_axis_iff _).mpr hZ
    obtain ⟨s,he⟩ := hz
    have hV : Y • axis t ∈ v.val := hY.symm ▸ mem_range_self t
    have hU : Y • axis t ∈ u.val := by
      rw [hX]
      refine ⟨s,?_⟩
      have hEq := congrArg (X • ·) he
      simpa [conjugateAxis,mul_smul,smul_inv_smul] using hEq
    exact Set.disjoint_left.mp (native_lifted_walls_disjoint Γ cut hs hUV) hU hV
  intro y hy z hz
  obtain ⟨t,rfl⟩ := hA ▸ hy
  obtain ⟨s,rfl⟩ := hB ▸ hz
  have h := marked_original_axial_walls_shore G hGI l l' k k' (cut i).period_pos hl'
    (cut j).period_pos hk' hMain (P⁻¹*A) (Q⁻¹*B) hOther
    (hOff L N hIJ P A hP hA) (hOff L' N' hIJ' Q B hQ hB) t s
  simp only [mul_smul] at h
  have hEq : l' = l*(if ε i then (-1 : ℝ) else 1) := by
    cases hi : ε i <;> simp [l',hi]
  rw [hEq,mul_assoc l,mul_assoc l] at h
  exact ((mul_pos_iff.mp h).resolve_right (fun hh => (cut i).period_pos.not_gt hh.1)).2

end WP.V5.Local.CutTree
