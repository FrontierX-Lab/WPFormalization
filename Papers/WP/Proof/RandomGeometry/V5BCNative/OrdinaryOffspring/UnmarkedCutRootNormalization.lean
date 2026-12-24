import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.UnmarkedRootGraftFibre
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootGraftShapeKernel

/-! The same original ordinary finite angular law has total mass one.
Summing its disjoint root-patch/forest fibres gives the exact ordinary
unbiased cut-root normalization, with the original red-tip convention. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.OrdinaryOffspring
open VertexRoot hiding halfType
open Common ComponentPruning ComponentPatch ComponentCuts ComponentOriginal CyclicReroot
open FixedCutProduct TerminalPort CutRootComparison
open WP.V5.Brownian.BC.Geometry

/-- Factor the original leaf weight over a full finite graft. -/
theorem ordinaryWholeGraft_leaf_weight (s : Shape) (t : LeafNodeIndex s → Shape) :
    (ENNReal.ofReal xiCrit) ^ (graftLeafShapes s t).numLeaves / (ENNReal.ofReal ordinaryQ) =
      (ENNReal.ofReal ordinaryQ) ^ (s.numLeaves - 1) *
        ∏ i : LeafNodeIndex s, ENNReal.ofReal xiCrit ^ (t i).numLeaves / ENNReal.ofReal ordinaryQ := by
  let q := ENNReal.ofReal ordinaryQ
  let u := ENNReal.ofReal xiCrit
  have hq₀ : q ≠ 0 := (ENNReal.ofReal_pos.mpr NativeQ.ordinaryQ_pos).ne'
  have hq : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hCard : Fintype.card (LeafNodeIndex s) = s.numLeaves := by
    rw [←Nat.card_eq_fintype_card,leafNodeIndex_card]
  change u ^ (graftLeafShapes s t).numLeaves / q =
    q ^ (s.numLeaves - 1) * ∏ i, u^(t i).numLeaves / q
  simp only [div_eq_mul_inv,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,hCard]
  rw [graftLeafShapes_numLeaves,←Finset.prod_pow_eq_pow_sum,←ENNReal.inv_pow]
  have hm : s.numLeaves = s.numLeaves - 1 + 1 := (Nat.sub_add_cancel s.numLeaves_pos).symm
  have hMul : q ^ (s.numLeaves - 1) * (q ^ s.numLeaves)⁻¹ = q⁻¹ := by
    conv_lhs => rhs; rw [hm,pow_succ]
    let a := q ^ (s.numLeaves - 1)
    change a * (a * q)⁻¹ = q⁻¹
    rw [ENNReal.mul_inv (Or.inl (pow_ne_zero _ hq₀)) (Or.inr hq₀)]
    exact ENNReal.mul_inv_cancel_left (pow_ne_zero _ hq₀) (ENNReal.pow_ne_top hq)
  -- Separate the same finite normalizer from the product of the child weights.
  calc
    _ = (∏ i, u ^ (t i).numLeaves) * q⁻¹ := rfl
    _ = (∏ i, u ^ (t i).numLeaves) * (q ^ (s.numLeaves - 1) * (q ^ s.numLeaves)⁻¹) := by rw [hMul]
    _ = _ := by ac_rfl

private theorem ordinaryGraftFull_weighted_fibre (t : Shape) (a : OrdinaryFiniteGraftIndex t) :
    (ENNReal.ofReal xiCrit ^ t.numLeaves / ENNReal.ofReal ordinaryQ) *
      WP.V5.BC.angleVolume t (ordinaryFiniteGraftFibre t a) =
      ENNReal.ofReal ordinaryQ ^ (a.val.skeleton.numLeaves - 1) *
        patchAngularVolume ⟨a.val.skeleton,a.val.red.map Sum.inr⟩ *
        (∏ i : LeafNodeIndex a.val.skeleton, ordinaryHalfShapeMass (a.val.children i)) := by
  rcases a with ⟨a,rfl⟩
  rw [ordinaryFiniteGraftFibre_measure]
  change _ = _ * _ * ∏ i : LeafNodeIndex a.skeleton, ordinaryHalfShapeMass (a.children i)
  unfold OrdinaryFiniteGraftShape.full
  rw [ordinaryWholeGraft_leaf_weight]
  let W (i : LeafNodeIndex a.skeleton) :=
    ENNReal.ofReal xiCrit ^ (a.children i).numLeaves / ENNReal.ofReal ordinaryQ
  let V (i : LeafNodeIndex a.skeleton) := cellMeasure (Real.pi / 2) (a.children i) univ
  let A := ENNReal.ofReal ordinaryQ ^ (a.skeleton.numLeaves - 1)
  let B := patchAngularVolume ⟨a.skeleton,a.red.map Sum.inr⟩
  change (A * ∏ i, W i) * (B * ∏ i, V i) = A * B * ∏ i, W i * V i
  rw [Finset.prod_mul_distrib]
  ac_rfl

/-- The original root weight includes exactly the forced trivial red branch. -/
theorem ordinaryPatchWeight_unmarked (s : Shape) (red : Option (LeafNodeIndex s)) :
    patchWeight ⟨s,red.map Sum.inr⟩ =
      ENNReal.ofReal ordinaryQ ^ (s.numLeaves - 1) *
        (if red.isSome then ordinaryHalfShapeMass .nil else 1) := by
  let p : PatchShape := ⟨s,red.map Sum.inr⟩
  have hd := blackPorts_redBit p
  rw [VertexRoot.totalDegree,leafIndex_card] at hd
  change blackPorts p + redBit p = s.numLeaves+1 at hd
  have hQ := NativeQ.ordinaryQ_pos
  have hξ : 0 ≤ xiCrit := by rw [←legacy_xi]; exact WP.V5.BC.criticalXi_pos.le
  have hs := s.numLeaves_pos
  cases red with
  | none =>
    have hre : redBit p = 0 := rfl
    have he : (blackPorts p : ℤ) - 2 = ((s.numLeaves-1:ℕ):ℤ) := by omega
    change ENNReal.ofReal (xiCrit ^ redBit p * ordinaryQ ^ ((blackPorts p:ℤ)-2)) =
      ENNReal.ofReal ordinaryQ ^ (s.numLeaves-1) * 1
    rw [hre,he,pow_zero,one_mul,zpow_natCast,ENNReal.ofReal_pow hQ.le,mul_one]
  | some j =>
    have hre : redBit p = 1 := rfl
    have he : (blackPorts p : ℤ) - 2 = ((s.numLeaves-1:ℕ):ℤ)-1 := by omega
    change ENNReal.ofReal (xiCrit ^ redBit p * ordinaryQ ^ ((blackPorts p:ℤ)-2)) =
      ENNReal.ofReal ordinaryQ ^ (s.numLeaves-1) * ordinaryHalfShapeMass .nil
    rw [hre,he,pow_one,zpow_sub₀ hQ.ne',zpow_natCast,zpow_one,
      ENNReal.ofReal_mul hξ,ENNReal.ofReal_div_of_pos hQ,ENNReal.ofReal_pow hQ.le]
    rw [ordinaryHalfShapeMass,halfNilAngleCell_univ,BinaryTree.numLeaves,pow_one,mul_one]
    simp only [div_eq_mul_inv]
    ac_rfl

private def ordinaryFiniteGraftIndexEquiv :
    (Σ t : Shape, OrdinaryFiniteGraftIndex t) ≃ OrdinaryFiniteGraftShape where
  toFun a := a.2.val
  invFun a := ⟨a.full,⟨a,rfl⟩⟩
  left_inv := by rintro ⟨t,a,h⟩; subst t; rfl
  right_inv := fun _ => rfl

private def ordinaryFiniteGraftWeight (a : OrdinaryFiniteGraftShape) : ℝ≥0∞ :=
  ENNReal.ofReal ordinaryQ ^ (a.skeleton.numLeaves - 1) *
    patchAngularVolume ⟨a.skeleton,a.red.map Sum.inr⟩ *
    ∏ i : LeafNodeIndex a.skeleton, ordinaryHalfShapeMass (a.children i)

/-- The pieces of the actual ordinary half-type law partition its full measure;
every branch in the original unmarked tree is retained. -/
private theorem ordinaryFiniteGraftWeight_tsum_eq_one :
    (∑' a : OrdinaryFiniteGraftShape, ordinaryFiniteGraftWeight a) = 1 := by
  let F (t : Shape) := ENNReal.ofReal xiCrit ^ t.numLeaves / ENNReal.ofReal ordinaryQ
  calc
    _ = ∑' p : Σ t : Shape, OrdinaryFiniteGraftIndex t,
        ordinaryFiniteGraftWeight p.2.val := (ordinaryFiniteGraftIndexEquiv.tsum_eq _).symm
    _ = ∑' t : Shape, ∑' a : OrdinaryFiniteGraftIndex t,
        F t * WP.V5.BC.angleVolume t (ordinaryFiniteGraftFibre t a) := by
      rw [← ENNReal.tsum_sigma]
      apply tsum_congr
      rintro ⟨t,a⟩
      exact (ordinaryGraftFull_weighted_fibre t a).symm
    _ = ∑' t : Shape, ordinaryHalfShapeMass t := by
      apply tsum_congr
      intro t
      rw [ENNReal.tsum_mul_left]
      change F t * _ = F t * cellMeasure (Real.pi/2) t univ
      rw [ordinaryFiniteGraftFibre_sum, Measure.sum_apply _ MeasurableSet.univ]
      simp_rw [Measure.restrict_apply_univ]
    _ = 1 := ordinary_critical_half_shape_mass_total

private theorem ordinary_unmarked_graft_side_shape_sum (s : Shape) (red : Option (LeafNodeIndex s)) :
    (∑' t : {t : LeafNodeIndex s → Shape // ∀ i, red = some i → t i = .nil},
      ∏ i : LeafNodeIndex s, ordinaryHalfShapeMass (t.val i)) =
      (if red.isSome then ordinaryHalfShapeMass .nil else 1) := by
  classical
  let f (i : LeafNodeIndex s) (t : Shape) :=
    if red = some i → t = .nil then ordinaryHalfShapeMass t else 0
  have hSum : (∑' t : {t : LeafNodeIndex s → Shape // ∀ i, red = some i → t i = .nil},
        ∏ i : LeafNodeIndex s, ordinaryHalfShapeMass (t.val i)) =
      ∑' t : LeafNodeIndex s → Shape, ∏ i : LeafNodeIndex s, f i (t i) := by
    let S : Set (LeafNodeIndex s → Shape) := {t | ∀ i, red = some i → t i = .nil}
    let w (t : LeafNodeIndex s → Shape) := ∏ i : LeafNodeIndex s, ordinaryHalfShapeMass (t i)
    change (∑' t : S, w t) = _
    rw [tsum_subtype S w]
    apply tsum_congr
    intro t
    simp only [f,Fintype.prod_ite_zero]
    by_cases ht : ∀ i, red = some i → t i = .nil
    · rw [Set.indicator_of_mem (show t ∈ S from ht),ite_eq_left ht]
    · rw [Set.indicator_of_notMem (show t ∉ S from ht),ite_eq_right ht]
  have hOne (i : LeafNodeIndex s) :
      (∑' t : Shape, f i t) = if red = some i then ordinaryHalfShapeMass .nil else 1 := by
    by_cases hi : red = some i
    · rw [ite_eq_left hi,tsum_eq_single (.nil : Shape)]
      · simp [f,hi]
      · intro t ht
        simp [f,hi,ht]
    · rw [ite_eq_right hi]
      simpa only [f,hi,false_implies,↓reduceIte,ordinaryHalfShapeMass] using ordinary_critical_half_shape_mass_total
  rw [hSum,tsum_product_finite]
  simp_rw [hOne]
  cases red with
  | none => simp
  | some i =>
    simpa only [Option.some.injEq,Option.isSome_some,↓reduceIte] using
      (Fintype.prod_ite_eq i (fun _ => ordinaryHalfShapeMass .nil))

private def ordinaryFiniteShapeRedEquiv :
    OrdinaryFiniteGraftShape ≃
      (Σ s : Shape, Σ red : Option (LeafNodeIndex s),
        {t : LeafNodeIndex s → Shape // ∀ i, red = some i → t i = .nil}) where
  toFun a := ⟨a.skeleton,a.red,⟨a.children,a.redNil⟩⟩
  invFun a := ⟨a.1,a.2.1,a.2.2.val,a.2.2.property⟩
  left_inv := by intro a; cases a; rfl
  right_inv := by rintro ⟨s,r,t,ht⟩; rfl

private theorem ordinaryFiniteGraftWeight_sum_by_root :
    (∑' a : OrdinaryFiniteGraftShape, ordinaryFiniteGraftWeight a) =
      ∑' s : Shape, ∑' red : Option (LeafNodeIndex s),
        patchWeight ⟨s,red.map Sum.inr⟩ * patchAngularVolume ⟨s,red.map Sum.inr⟩ := by
  rw [← ordinaryFiniteShapeRedEquiv.symm.tsum_eq,
    ENNReal.tsum_sigma']
  apply tsum_congr
  intro s
  rw [ENNReal.tsum_sigma']
  apply tsum_congr
  intro red
  change (∑' t : {t : LeafNodeIndex s → Shape // ∀ i, red = some i → t i = .nil},
    (ENNReal.ofReal ordinaryQ ^ (s.numLeaves - 1) * patchAngularVolume ⟨s,red.map Sum.inr⟩) *
      ∏ i, ordinaryHalfShapeMass (t.val i)) = _
  rw [ENNReal.tsum_mul_left,ordinary_unmarked_graft_side_shape_sum,ordinaryPatchWeight_unmarked]
  ac_rfl

private def ordinaryAllowedPatchEquiv :
    (Σ s : Shape, Option (LeafNodeIndex s)) ≃ {p : PatchShape // ¬RootPortRed p} where
  toFun a := ⟨⟨a.1,a.2.map Sum.inr⟩, by rcases a with ⟨s,r⟩; cases r <;> simp [RootPortRed]⟩
  invFun p :=
    ⟨p.val.shape, match p.val.redLeaf with | some (.inr i) => some i | _ => none⟩
  left_inv := by rintro ⟨s,r⟩; cases r <;> rfl
  right_inv := by
    rintro ⟨⟨s,r⟩,hr⟩
    cases r with
    | none => rfl
    | some i =>
      rcases i with u | j
      · cases u
        exact (hr rfl).elim
      · rfl

/-- The exact total mass from the full actual unmarked ordinary finite tree.
The marked-spine mean is independent of this unbiased normalization. -/
theorem cutRootMeasure_total_eq_one : cutRootMeasure univ = 1 := by
  classical
  rw [cutRootMeasure,Measure.restrict_apply_univ,cutRootSeedSet,
    rootPatchMeasure_shapeEvent (fun p : PatchShape => ¬RootPortRed p)]
  calc
    _ = ∑' p : {p : PatchShape // ¬RootPortRed p}, patchWeight p.val * patchAngularVolume p.val := by
      let S : Set PatchShape := {p | ¬RootPortRed p}
      let f (p : PatchShape) := patchWeight p * patchAngularVolume p
      change _ = ∑' p : S, f p
      rw [tsum_subtype S f]
      apply tsum_congr
      intro p
      by_cases h : ¬RootPortRed p <;> simp [Set.indicator,f,S,h]
    _ = ∑' a : Σ s : Shape, Option (LeafNodeIndex s),
        patchWeight ⟨a.1,a.2.map Sum.inr⟩ * patchAngularVolume ⟨a.1,a.2.map Sum.inr⟩ :=
      (ordinaryAllowedPatchEquiv.tsum_eq _).symm
    _ = 1 := by
      rw [ENNReal.tsum_sigma',←ordinaryFiniteGraftWeight_sum_by_root]
      exact ordinaryFiniteGraftWeight_tsum_eq_one

theorem cutRootDegreeMeasure_total_eq_one : cutRootDegreeMeasure univ = 1 :=
  cutRootDegreeMeasure_total.trans cutRootMeasure_total_eq_one

theorem cutRootMeasure_probability : IsProbabilityMeasure cutRootMeasure :=
  ⟨cutRootMeasure_total_eq_one⟩

theorem original_unmarked_offspring_total_one : (∑' k : ℕ, rawOffspringWeight k) = 1 :=
  cutRootDegreeMeasure_univ_eq_weight_sum.symm.trans cutRootDegreeMeasure_total_eq_one

end WP.V5.Brownian.BC.OrdinaryOffspring
