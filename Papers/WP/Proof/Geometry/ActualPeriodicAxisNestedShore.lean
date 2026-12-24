import Papers.WP.Proof.Geometry.ActualCyclicCutShoreSigns
import Mathlib.Order.Interval.Set.Infinite

/-! A true axial representative crosses a locally finite nested family
of original periodic cuff walls. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

variable (Δ : Subgroup SL(2, ℝ)) [IsCancelSMul Δ ℍ]

/-- The strict original signed half-plane of one actual lifted cuff. -/
def originalOpenCutSide (c : Classes.Primitive Δ) (g : Δ) (b : Bool) : Set ℍ :=
  {x | x ∉ axisLift Δ c g ∧ cutLiftSide Δ x c g = b}

omit [IsCancelSMul Δ ℍ] in
private theorem axisLift_smul_mem_iff (c : Classes.Primitive Δ) (d g : Δ) (x : ℍ) :
    d • x ∈ axisLift Δ c (d * g) ↔ x ∈ axisLift Δ c g := by
  rw [← original_cutAxisLift_translate]
  constructor
  · rintro ⟨y,hy,he⟩
    have h := (OrbitSurface.isometry_action Δ d).injective he
    exact h ▸ hy
  · exact mem_image_of_mem _

/-- The half-plane is transported by exactly the original deck element
that transports its labelled boundary line. -/
theorem originalOpenCutSide_smul_iff (c : Classes.Primitive Δ) (d g : Δ) (b : Bool) (x : ℍ) :
    d • x ∈ originalOpenCutSide Δ c (d * g) b ↔ x ∈ originalOpenCutSide Δ c g b := by
  unfold originalOpenCutSide
  rw [mem_ofPred_eq,mem_ofPred_eq,axisLift_smul_mem_iff,original_cutLiftSide_translate]

/-- A different deck name for the same original lifted line keeps both signed shores. -/
theorem original_same_line_cut_sign (c : Classes.Primitive Δ) (g e : Δ)
    (hLine : axisLift Δ c g = axisLift Δ c e) (x : ℍ) :
    cutLiftSide Δ x c g = cutLiftSide Δ x c e := by
  let δ := e * g⁻¹
  have hδ : δ * g = e := by simp [δ,mul_assoc]
  have hPres : (fun y : ℍ => δ • y) '' axisLift Δ c g = axisLift Δ c g := by
    rw [original_cutAxisLift_translate,hδ,hLine]
  let P := liftFrame Δ c g
  have hPres' (t : ℝ) : (δ : SL(2, ℝ)) • conjugateAxis P t ∈ range (conjugateAxis P) := by
    rw [← axisLift_eq_normalized]
    exact hPres.subset (mem_image_of_mem _ ((axisLift_eq_normalized Δ c g).symm ▸ mem_range_self t))
  have hSign := (line_stabilizer_real_sign Δ P δ hPres' (δ⁻¹ • x)).1
  have hSign' : cutLiftSide Δ x c g = cutLiftSide Δ (δ⁻¹ • x) c g := by
    apply decide_eq_decide.mpr
    rw [boundaryAffine_neg_iff,boundaryAffine_neg_iff]
    change ((P⁻¹ • ((δ : SL(2, ℝ)) • (((δ⁻¹ : Δ) : SL(2, ℝ)) • x)))).re < 0 ↔ _ at hSign
    simp only [Subgroup.coe_inv,smul_inv_smul] at hSign
    exact hSign
  rw [hSign',← original_cutLiftSide_translate Δ (δ⁻¹ • x) c δ g,smul_inv_smul,hδ]

private theorem original_cut_sign_eq_on_preconnected_avoiding
    (c : Classes.Primitive Δ) (g : Δ) {S : Set ℍ} (hS : IsPreconnected S)
    (hAvoid : Disjoint S (axisLift Δ c g)) (x y : ℍ) (hx : x ∈ S) (hy : y ∈ S) :
    cutLiftSide Δ x c g = cutLiftSide Δ y c g := by
  let A := boundaryAxisAffine (liftFrame Δ c g)
  have hNo (z : ℍ) (hz : z ∈ S) : A (klein z) ≠ 0 := by
    intro he
    have he' : z ∈ axisLift Δ c g := by
      rw [axisLift_eq_normalized]
      exact (boundaryAxisAffine_zero_iff _ _).mp he
    exact Set.disjoint_left.mp hAvoid hz he'
  obtain hPos | hNeg :=
    same_strict_sign hS (fun z => A (klein z)) (A.continuous.comp continuous_klein).continuousOn
      hNo x y hx hy
  · change decide (A (klein x) < 0) = decide (A (klein y) < 0)
    simp only [hPos.1.not_gt,hPos.2.not_gt,decide_false]
  · change decide (A (klein x) < 0) = decide (A (klein y) < 0)
    simp only [hNeg.1,hNeg.2,decide_true]

/-- Any connected set avoiding a whole original cuff lift lies within
the strict shore indicated by any one of its points. -/
theorem original_connected_subset_open_cut_shore
    (c : Classes.Primitive Δ) (g : Δ) (b : Bool) {S : Set ℍ} (hS : IsPreconnected S)
    (hAvoid : Disjoint S (axisLift Δ c g)) (q : ℍ) (hq : q ∈ S)
    (hSide : q ∈ originalOpenCutSide Δ c g b) :
    S ⊆ originalOpenCutSide Δ c g b := by
  intro x hx
  exact ⟨Set.disjoint_left.mp hAvoid hx,
    (original_cut_sign_eq_on_preconnected_avoiding Δ c g hS hAvoid x q hx hq).trans hSide.2⟩

/-- Both strict original lifted half-planes are genuinely connected. -/
theorem originalOpenCutSide_preconnected (c : Classes.Primitive Δ) (g : Δ) (b : Bool) :
    IsPreconnected (originalOpenCutSide Δ c g b) := by
  let A := boundaryAxisAffine (liftFrame Δ c g)
  have hZero (x : ℍ) : A (klein x) = 0 ↔ x ∈ axisLift Δ c g := by
    rw [axisLift_eq_normalized]
    exact boundaryAxisAffine_zero_iff _ _
  cases b
  · have hSet : originalOpenCutSide Δ c g false = {x | (-A) (klein x) < 0} := by
      ext x
      change (x ∉ axisLift Δ c g ∧ decide (A (klein x) < 0) = false) ↔
        (-A) (klein x) < 0
      rw [← hZero,decide_eq_false_iff_not,ContinuousAffineMap.neg_apply,neg_lt_zero]
      exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h.2) (Ne.symm h.1),
        fun h => ⟨h.ne',h.not_gt⟩⟩
    exact hSet.symm ▸ affine_open_side_preconnected (-A)
  · have hSet : originalOpenCutSide Δ c g true = {x | A (klein x) < 0} := by
      ext x
      change (x ∉ axisLift Δ c g ∧ decide (A (klein x) < 0) = true) ↔ A (klein x) < 0
      rw [← hZero,decide_eq_true_iff]
      exact ⟨And.right,fun h => ⟨h.ne,h⟩⟩
    exact hSet.symm ▸ affine_open_side_preconnected A

/-- A strict shore avoiding an older wall nests inside the old strict
shore as soon as one actual point lies in both. -/
theorem original_open_cut_shore_subset_of_disjoint_wall (c : Classes.Primitive Δ)
    (g e : Δ) (b a : Bool) (q : ℍ)
    (hDisj : Disjoint (originalOpenCutSide Δ c e a) (axisLift Δ c g))
    (hq : q ∈ originalOpenCutSide Δ c e a) (hp : q ∈ originalOpenCutSide Δ c g b) :
    originalOpenCutSide Δ c e a ⊆ originalOpenCutSide Δ c g b :=
  original_connected_subset_open_cut_shore Δ c g b (originalOpenCutSide_preconnected Δ c e a)
    hDisj q hq hp

/-- The strict shores from one actual deck translate nest for all
integer turns whenever the first deck translate nests. -/
theorem original_open_cut_shores_antitone_deck (c : Classes.Primitive Δ) (g d : Δ) (b : Bool)
    (hNest : originalOpenCutSide Δ c (d * g) b ⊆ originalOpenCutSide Δ c g b) :
    Antitone (fun i : ℤ => originalOpenCutSide Δ c (d^i * g) b) := by
  apply antitone_int_of_succ_le
  intro i y hy
  let x := (d^i)⁻¹ • y
  have he : d^i • x = y := smul_inv_smul _ _
  have hx₁ : x ∈ originalOpenCutSide Δ c (d * g) b := by
    apply (originalOpenCutSide_smul_iff Δ c (d^i) (d * g) b x).mp
    rw [he,← mul_assoc,show d^i * d = d^(i+1) by rw [zpow_add,zpow_one]]
    exact hy
  simpa only [he] using (originalOpenCutSide_smul_iff Δ c (d^i) g b x).mpr (hNest hx₁)

variable [DiscreteTopology Δ]

set_option maxHeartbeats 850000 in
-- Discreteness makes the finitely many walls meeting one compact joining path decisive.
/-- A connected deck-invariant line cannot miss the generating cuff
lift of a strictly nested sequence of actual deck-translated shores.
The hypothesis uses one step and one genuine point between the walls. -/
theorem actual_invariant_line_meets_nested_cut_wall
    (F : Finset (Classes.Primitive Δ)) (c : Classes.Primitive Δ) (hc : c ∈ F)
    (g d : Δ) (b : Bool) (q : ℍ)
    (hNest : originalOpenCutSide Δ c (d * g) b ⊆ originalOpenCutSide Δ c g b)
    (hq₀ : q ∈ originalOpenCutSide Δ c g b) (hq₁ : q ∉ originalOpenCutSide Δ c (d * g) b)
    (S : Set ℍ) (hS : IsConnected S) (hDeck : d ∈ MulAction.stabilizer Δ S) :
    (S ∩ axisLift Δ c g).Nonempty := by
  by_contra hEmpty
  have hAvoid : Disjoint S (axisLift Δ c g) := Set.disjoint_iff_inter_eq_empty.mpr
    (Set.not_nonempty_iff_eq_empty.mp hEmpty)
  let H (i : ℤ) := originalOpenCutSide Δ c (d^i * g) b
  let L (i : ℤ) : liftLines Δ F := ⟨axisLift Δ c (d^i * g),c,hc,d^i*g,rfl⟩
  have hShift (i j : ℤ) (x : ℍ) : d^i • x ∈ H (i+j) ↔ x ∈ H j := by
    change _ ∈ originalOpenCutSide Δ c (d^(i+j) * g) b ↔ _
    rw [zpow_add,mul_assoc,originalOpenCutSide_smul_iff]
  have hQ₀ : q ∈ H 0 := by simpa only [H,zpow_zero,one_mul] using hq₀
  have hQ₁ : q ∉ H 1 := by simpa only [H,zpow_one] using hq₁
  have hN : Antitone H := original_open_cut_shores_antitone_deck Δ c g d b hNest
  have hStrict (i j : ℤ) (hij : i < j) : H i ≠ H j := by
    intro he
    let x := d^i • q
    have hi : x ∈ H i := by simpa only [add_zero] using (hShift i 0 q).mpr hQ₀
    have hj : x ∈ H (i+1) := hN (Int.add_one_le_iff.mpr hij) (he ▸ hi)
    exact hQ₁ ((hShift i 1 q).mp hj)
  have hInj : Function.Injective L := by
    intro i j hij
    by_contra hne
    have hLine : axisLift Δ c (d^i * g) = axisLift Δ c (d^j * g) :=
      congrArg Subtype.val hij
    have hEq : H i = H j := by
      ext x
      simp only [H,originalOpenCutSide,mem_ofPred_eq,hLine]
      rw [original_same_line_cut_sign Δ c (d^i * g) (d^j * g) hLine x]
    exact (lt_or_gt_of_ne hne).elim (fun h => hStrict i j h hEq)
      (fun h => hStrict j i h hEq.symm)
  obtain ⟨p,hp⟩ := hS.nonempty
  have hSInv (i : ℤ) : (d^i)⁻¹ • p ∈ S := by
    have he := MulAction.mem_stabilizer_iff.mp ((MulAction.stabilizer Δ S).inv_mem
      ((MulAction.stabilizer Δ S).zpow_mem hDeck i))
    rw [← he]
    exact ⟨p,hp,rfl⟩
  have hP (i : ℤ) : p ∈ H i ↔ p ∈ H 0 := by
    let x := (d^i)⁻¹ • p
    have h := hShift i 0 x
    rw [smul_inv_smul,add_zero] at h
    rw [h]
    simp only [H,zpow_zero,one_mul,originalOpenCutSide,mem_ofPred_eq]
    constructor
    · rintro ⟨_,he⟩
      exact ⟨Set.disjoint_left.mp hAvoid hp,
        (original_cut_sign_eq_on_preconnected_avoiding Δ c g hS.isPreconnected hAvoid
          _ _ hp (hSInv i)).trans he⟩
    · rintro ⟨_,he⟩
      exact ⟨Set.disjoint_left.mp hAvoid (hSInv i),
        (original_cut_sign_eq_on_preconnected_avoiding Δ c g hS.isPreconnected hAvoid
          _ _ (hSInv i) hp).trans he⟩
  let γ : Path q p := PathConnectedSpace.somePath q p
  let Z := range γ
  have hZ : IsCompact Z := isCompact_range γ.continuous
  have hZpre : IsPreconnected Z := isPreconnected_range γ.continuous
  have hqZ : q ∈ Z := ⟨0,γ.source⟩
  have hpZ : p ∈ Z := ⟨1,γ.target⟩
  let M := {J : liftLines Δ F | ((J : Set ℍ) ∩ Z).Nonempty}
  have hM : M.Finite := (liftLines_locallyFinite Δ F).finite_nonempty_inter_compact hZ
  have hFin : {i : ℤ | ((L i : Set ℍ) ∩ Z).Nonempty}.Finite :=
    hM.preimage (f := L) hInj.injOn
  have hMeet (i : ℤ) (h : (p ∈ H i ↔ q ∈ H i) → False) :
      ((L i : Set ℍ) ∩ Z).Nonempty := by
    by_contra hn
    have hD : Disjoint Z (axisLift Δ c (d^i * g)) :=
      (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hn)).symm
    apply h
    constructor
    · exact fun hp' => original_connected_subset_open_cut_shore Δ c (d^i*g) b
        hZpre hD p hpZ hp' hqZ
    · exact fun hq' => original_connected_subset_open_cut_shore Δ c (d^i*g) b
        hZpre hD q hqZ hq' hpZ
  by_cases hp₀ : p ∈ H 0
  · apply (Set.Ici_infinite (1 : ℤ)).not_finite
    apply hFin.subset
    intro i hi
    apply hMeet i
    intro h
    exact hQ₁ (hN hi (h.mp ((hP i).mpr hp₀)))
  · apply (Set.Iic_infinite (0 : ℤ)).not_finite
    apply hFin.subset
    intro i hi
    apply hMeet i
    intro h
    exact hp₀ ((hP i).mp (h.mpr (hN hi hQ₀)))

end WP.Geometry.HyperbolicModel.FiniteCut
