import Papers.WP.Proof.Geometry.ActualPeriodicAxisNestedShore
import Papers.WP.Proof.Geometry.ActualLiftLineNearestPair
import Mathlib.Data.Int.LeastGreatest

/-! One genuine old-cuff nested translation gives a uniformly positive
actual displacement of the closing original deck matrix. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial Axial.AxisClassification
open WP.Geometry.HyperbolicDirichlet

variable (Δ : Subgroup SL(2, ℝ)) [IsCancelSMul Δ ℍ] [DiscreteTopology Δ]

omit [DiscreteTopology Δ] in
private theorem original_shore_witness_opposite_ends_meet_wall
    (S : Set ℍ) (hS : IsPreconnected S) (c : Classes.Primitive Δ) (g : Δ) (b : Bool)
    (x y : ℍ) (hx : x ∈ S) (hy : y ∈ S)
    (h₀ : x ∈ originalOpenCutSide Δ c g b) (h₁ : y ∉ originalOpenCutSide Δ c g b) :
    ((axisLift Δ c g) ∩ S).Nonempty := by
  by_contra hn
  have hD : Disjoint S (axisLift Δ c g) :=
    (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hn)).symm
  exact h₁ (original_connected_subset_open_cut_shore Δ c g b hS hD x hx h₀ hy)

set_option maxHeartbeats 1000000 in
-- The two distinct old lifts met in a double turn use the actual uniform collar separation.
/-- A strict original deck advance between two lifted shores implies a
uniform strictly positive displacement, hence excludes parabolic and
identity closing matrices before invoking geodesic straightening. -/
theorem actual_strict_nested_cut_deck_is_hyperbolic
    (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ e ∈ F, c ≠ e → Disjoint (Classes.trace Δ c) (Classes.trace Δ e))
    (c : Classes.Primitive Δ) (hc : c ∈ F) (g d : Δ) (b : Bool) (q : ℍ)
    (hNest : originalOpenCutSide Δ c (d * g) b ⊆ originalOpenCutSide Δ c g b)
    (hq₀ : q ∈ originalOpenCutSide Δ c g b) (hq₁ : q ∉ originalOpenCutSide Δ c (d * g) b) :
    2 < |Matrix.trace (d : SL(2, ℝ)).val| := by
  let H (i : ℤ) := originalOpenCutSide Δ c (d^i * g) b
  let L (i : ℤ) : liftLines Δ F := ⟨axisLift Δ c (d^i * g),c,hc,d^i*g,rfl⟩
  have hQ₀ : q ∈ H 0 := by simpa only [H,zpow_zero,one_mul] using hq₀
  have hQ₁ : q ∉ H 1 := by simpa only [H,zpow_one] using hq₁
  have hN : Antitone H := original_open_cut_shores_antitone_deck Δ c g d b hNest
  have hShift (i j : ℤ) (x : ℍ) : d^i • x ∈ H (i+j) ↔ x ∈ H j := by
    change _ ∈ originalOpenCutSide Δ c (d^(i+j) * g) b ↔ _
    rw [zpow_add,mul_assoc,originalOpenCutSide_smul_iff]
  have hStrict (i j : ℤ) (hij : i < j) : H i ≠ H j := by
    intro he
    let x := d^i • q
    have hi : x ∈ H i := by simpa only [add_zero] using (hShift i 0 q).mpr hQ₀
    have hj : x ∈ H (i+1) := hN (Int.add_one_le_iff.mpr hij) (he ▸ hi)
    exact hQ₁ ((hShift i 1 q).mp hj)
  have hInj : Function.Injective L := by
    intro i j hij
    by_contra hne
    have hLine : axisLift Δ c (d^i * g) = axisLift Δ c (d^j * g) := congrArg Subtype.val hij
    have hEq : H i = H j := by
      ext x
      simp only [H,originalOpenCutSide,mem_ofPred_eq,hLine]
      rw [original_same_line_cut_sign Δ c (d^i * g) (d^j * g) hLine x]
    exact (lt_or_gt_of_ne hne).elim (fun h => hStrict i j h hEq)
      (fun h => hStrict j i h hEq.symm)
  obtain ⟨_,_,_,_,_,u,_,v,_,hWidth,hMin⟩ := exists_actual_closest_distinct_lift_pair Δ F
    (liftLines_pairwise_disjoint Δ F hs hd)
    ⟨L 0,(L 0).property,L 1,(L 1).property,
      fun he => zero_ne_one (hInj (Subtype.ext he))⟩
  let W := dist u v
  have hBracket (x : ℍ) : ∃ i : ℤ, x ∈ H i ∧ x ∉ H (i+1) := by
    let γ : Path q x := PathConnectedSpace.somePath q x
    let Z := range γ
    have hZ : IsCompact Z := isCompact_range γ.continuous
    have hZpre : IsPreconnected Z := isPreconnected_range γ.continuous
    have hqZ : q ∈ Z := ⟨0,γ.source⟩
    have hxZ : x ∈ Z := ⟨1,γ.target⟩
    let M := {J : liftLines Δ F | ((J : Set ℍ) ∩ Z).Nonempty}
    have hM : M.Finite := (liftLines_locallyFinite Δ F).finite_nonempty_inter_compact hZ
    have hFin : {i : ℤ | ((L i : Set ℍ) ∩ Z).Nonempty}.Finite := hM.preimage (f := L) hInj.injOn
    have hPos : ∃ i : ℤ, x ∈ H i := by
      by_contra! hNeg
      apply (Set.Iic_infinite (0 : ℤ)).not_finite
      apply hFin.subset
      intro i hi
      exact original_shore_witness_opposite_ends_meet_wall Δ Z hZpre c (d^i*g) b
        q x hqZ hxZ (hN hi hQ₀) (hNeg i)
    have hNeg : ∃ i : ℤ, x ∉ H i := by
      by_contra! hAll
      apply (Set.Ici_infinite (1 : ℤ)).not_finite
      apply hFin.subset
      intro i hi
      exact original_shore_witness_opposite_ends_meet_wall Δ Z hZpre c (d^i*g) b
        x q hxZ hqZ (hAll i) (fun h => hQ₁ (hN hi h))
    obtain ⟨j,hj⟩ := hNeg
    obtain ⟨i,hi,hMax⟩ := Int.exists_greatest_of_bdd
      ⟨j,fun k hk => le_of_not_gt (fun h => hj (hN h.le hk))⟩ hPos
    exact ⟨i,hi,fun h => (lt_add_one i).not_ge (hMax _ h)⟩
  have hBound (x : ℍ) : W/2 ≤ dist x (d • x) := by
    obtain ⟨i,hi,hi'⟩ := hBracket x
    let y := d^(2 : ℤ) • x
    have hy : y ∈ H (i+2) := by
      simpa only [add_comm] using (hShift 2 i x).mpr hi
    have hy₁ : y ∈ H (i+1) := hN (by omega) hy
    have hx₂ : x ∉ H (i+2) := fun h => hi' (hN (by omega) h)
    obtain ⟨a,ha,⟨s,rfl⟩,⟨t,ht⟩,_⟩ := kleinSegment_isometric_line x y
    let K := a '' uIcc s t
    have hK : IsPreconnected K := isPreconnected_uIcc.image _ ha.continuous.continuousOn
    have hxK : a s ∈ K := mem_image_of_mem _ left_mem_uIcc
    have hyK : y ∈ K := ⟨t,right_mem_uIcc,ht⟩
    obtain ⟨z,hzL,⟨z',hz',rfl⟩⟩ := original_shore_witness_opposite_ends_meet_wall Δ K hK
      c (d^(i+1)*g) b y (a s) hyK hxK hy₁ hi'
    obtain ⟨w,hwL,⟨w',hw',rfl⟩⟩ := original_shore_witness_opposite_ends_meet_wall Δ K hK
      c (d^(i+2)*g) b y (a s) hyK hxK hy hx₂
    have hSep : (L (i+1) : Set ℍ) ≠ L (i+2) := by
      intro he
      have h := hInj (Subtype.ext he)
      omega
    have hGeod : dist (a z') (a w') ≤ dist (a s) y := by
      rw [← ht,ha.dist_eq,ha.dist_eq]
      exact Real.dist_le_of_mem_uIcc hz' hw'
    have hLower : W ≤ dist (a z') (a w') := hMin _ (L (i+1)).property _ (L (i+2)).property
      hSep _ hzL _ hwL
    have hTri := dist_triangle (a s) (d • a s) y
    have hDist : dist (d • a s) y = dist (a s) (d • a s) := by
      change dist (d • a s) (d^(2 : ℤ) • a s) = _
      rw [show d^(2 : ℤ) = d*d by rw [zpow_ofNat,pow_two],mul_smul]
      exact (OrbitSurface.isometry_action Δ d).dist_eq _ _
    rw [hDist] at hTri
    linarith only [hLower,hGeod,hTri]
  by_contra! hn
  have he : |Matrix.trace (d : SL(2, ℝ)).val| = 2 :=
    le_antisymm hn (FreeLoops.abs_trace_ge_two Δ d)
  have hW : 0 < W/2 := half_pos hWidth
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).mp he with hp | hn
  · obtain ⟨x,hx⟩ := exists_small_displacement_of_trace_two (d : SL(2, ℝ)) hp (W/2) hW
    exact hx.not_ge (hBound x)
  · have hMinus : Matrix.trace (-(d : SL(2, ℝ))).val = 2 := by
      simpa using congrArg Neg.neg hn
    obtain ⟨x,hx⟩ := exists_small_displacement_of_trace_two (-(d : SL(2, ℝ))) hMinus (W/2) hW
    rw [neg_smul] at hx
    exact hx.not_ge (hBound x)

end WP.Geometry.HyperbolicModel.FiniteCut
