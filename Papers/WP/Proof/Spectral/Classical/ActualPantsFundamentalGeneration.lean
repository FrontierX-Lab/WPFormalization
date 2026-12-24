import Hatcher.VanKampen.BinaryVanKampen
import Papers.WP.Proof.Topology.Clutching.PuncturedLoopClassification
import Papers.WP.Proof.Geometry.ActualCorePI1.HomotopyMaps
import Papers.WP.Proof.Local.WeilPetersson.ReferencePants
import Mathlib.GroupTheory.Finiteness
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Finite generation of the actual twice-punctured plane's fundamental group. -/

noncomputable section
set_option autoImplicit false

open scoped unitInterval
open Set WP.V5.Local.FN WP.ComplexPhaseHomotopy WP.V5.Stage1.CorePI1

namespace WP.V5.Spectral.Classical

private def leftSet : Set PantsInterior := {z | z.val.re < 1}
private def rightSet : Set PantsInterior := {z | 0 < z.val.re}
private def midPoint : PantsInterior := ⟨(1 / 2 : ℂ), by constructor <;> norm_num⟩
private def midLeft : leftSet := ⟨midPoint, by norm_num [leftSet, midPoint]⟩
private def midRight : rightSet := ⟨midPoint, by norm_num [rightSet, midPoint]⟩
private def logTwo : ℝ := Real.log 2
private theorem logTwo_pos : 0 < logTwo := Real.log_pos (by norm_num)

private def leftPlaneHomeomorph : ℂ ≃ₜ {z : ℂ // z.re < 1} where
  toFun z := ⟨⟨1 - Real.exp (-logTwo * z.re), z.im⟩, sub_lt_self 1 (Real.exp_pos _)⟩
  invFun z := ⟨-Real.log (1 - z.val.re) / logTwo, z.val.im⟩
  left_inv z := by
    apply Complex.ext
    · change -Real.log (1 - (1 - Real.exp (-logTwo * z.re))) / logTwo = z.re
      rw [show 1 - (1 - Real.exp (-logTwo * z.re)) = Real.exp (-logTwo * z.re) by ring, Real.log_exp]
      field_simp [logTwo_pos.ne']
    · rfl
  right_inv z := by
    apply Subtype.ext
    apply Complex.ext
    · change 1 - Real.exp (-logTwo * (-Real.log (1 - z.val.re) / logTwo)) = z.val.re
      have hExp : -logTwo * (-Real.log (1 - z.val.re) / logTwo) = Real.log (1 - z.val.re) := by
        field_simp [logTwo_pos.ne']
      rw [hExp, Real.exp_log (sub_pos.mpr z.property)]
      ring
    · rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hRe : Continuous (fun z : ℂ => 1 - Real.exp (-logTwo * z.re)) := by fun_prop
    convert (Complex.continuous_ofReal.comp hRe).add
      ((Complex.continuous_ofReal.comp Complex.continuous_im).mul (continuous_const (y := Complex.I))) using 1
    funext z
    apply Complex.ext <;> simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      add_zero, zero_add, mul_zero, zero_mul, sub_zero, mul_one]
  continuous_invFun := by
    have hArg : Continuous (fun z : {z : ℂ // z.re < 1} => 1 - z.val.re) := by fun_prop
    have hLog : Continuous (fun z : {z : ℂ // z.re < 1} => Real.log (1 - z.val.re)) :=
      hArg.log (fun z => (sub_pos.mpr z.property).ne')
    convert (Complex.continuous_ofReal.comp (hLog.neg.div_const logTwo)).add
      ((Complex.continuous_ofReal.comp (Complex.continuous_im.comp continuous_subtype_val)).mul
        (continuous_const (y := Complex.I))) using 1
    funext z
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

private theorem leftPlaneHomeomorph_zero : leftPlaneHomeomorph (0 : ℂ) = ⟨0, by norm_num⟩ := by
  apply Subtype.ext
  apply Complex.ext <;> simp [leftPlaneHomeomorph]

private def leftCoverHomeomorph : PuncturedComplex ≃ₜ leftSet := by
  refine (leftPlaneHomeomorph.subtype (q := fun z => z.val ≠ 0) ?_).trans ?_
  · intro z
    constructor
    · intro hz he
      apply hz
      apply leftPlaneHomeomorph.injective
      rw [leftPlaneHomeomorph_zero]
      exact Subtype.ext he
    · intro hz he
      exact hz (by rw [he, leftPlaneHomeomorph_zero])
  · refine
      { toFun := fun z => ⟨⟨z.val.val, z.property, fun he => ?_⟩, z.val.property⟩
        invFun := fun z => ⟨⟨z.val.val, z.property⟩, z.val.property.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ |>.subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ |>.subtype_mk _ }
    have h := z.val.property
    rw [he] at h
    exact lt_irrefl _ h

private theorem leftCoverHomeomorph_one : leftCoverHomeomorph nonzeroOne =
    midLeft := by
  apply Subtype.ext
  apply Subtype.ext
  apply Complex.ext
  · change 1 - Real.exp (-logTwo * (1 : ℂ).re) = (1 / 2 : ℂ).re
    rw [Complex.one_re, mul_one, Real.exp_neg, logTwo, Real.exp_log (by norm_num : 0 < (2 : ℝ))]
    norm_num
  · norm_num [leftCoverHomeomorph, leftPlaneHomeomorph, nonzeroOne, midLeft, midPoint]

private theorem reflection_mem (z : PantsInterior) : (1 - z.val : ℂ) ≠ 0 ∧ (1 - z.val : ℂ) ≠ 1 := by
  constructor
  · exact fun h => z.property.2 (sub_eq_zero.mp h).symm
  · intro h
    apply z.property.1
    exact sub_eq_self.mp h

private def pantsReflection : PantsInterior ≃ₜ PantsInterior where
  toFun z := ⟨1 - z.val, reflection_mem z⟩
  invFun z := ⟨1 - z.val, reflection_mem z⟩
  left_inv z := Subtype.ext (by dsimp; ring)
  right_inv z := Subtype.ext (by dsimp; ring)
  continuous_toFun := (show Continuous (fun z : PantsInterior => (1 : ℂ) - z.val) from
    continuous_const.sub continuous_subtype_val).subtype_mk reflection_mem
  continuous_invFun := (show Continuous (fun z : PantsInterior => (1 : ℂ) - z.val) from
    continuous_const.sub continuous_subtype_val).subtype_mk reflection_mem

private def coverReflection : leftSet ≃ₜ rightSet :=
  pantsReflection.subtype (fun z => by
    change z.val.re < 1 ↔ 0 < (1 - z.val).re
    rw [Complex.sub_re, Complex.one_re]
    exact sub_pos.symm)

private theorem coverReflection_midPoint : coverReflection midLeft =
    midRight := by
  apply Subtype.ext
  apply Subtype.ext
  change 1 - (1 / 2 : ℂ) = 1 / 2
  norm_num

private def left_mid_cyclic_equiv :
    FundamentalGroup leftSet midLeft ≃*
      Multiplicative ℤ := by
  rw [← leftCoverHomeomorph_one]
  exact (MulEquiv.ofBijective (FundamentalGroup.map
    (⟨leftCoverHomeomorph, leftCoverHomeomorph.continuous⟩ : C(PuncturedComplex, leftSet)) nonzeroOne)
    (pi1_map_homeomorph_bijective leftCoverHomeomorph nonzeroOne)).symm.trans puncturedFundamentalGroupEquiv

private def right_mid_cyclic_equiv :
    FundamentalGroup rightSet midRight ≃*
      Multiplicative ℤ := by
  rw [← coverReflection_midPoint]
  exact (MulEquiv.ofBijective (FundamentalGroup.map (⟨coverReflection, coverReflection.continuous⟩ :
    C(leftSet, rightSet)) midLeft)
    (pi1_map_homeomorph_bijective coverReflection midLeft)).symm.trans
      left_mid_cyclic_equiv

private theorem puncturedPlane_pathConnected : PathConnectedSpace PuncturedComplex :=
  (unitsHomeomorphNeZero (G₀ := ℂ)).surjective.pathConnectedSpace
    (unitsHomeomorphNeZero (G₀ := ℂ)).continuous

private theorem leftSet_pathConnected : IsPathConnected leftSet := by
  let : PathConnectedSpace PuncturedComplex := puncturedPlane_pathConnected
  exact isPathConnected_iff_pathConnectedSpace.mpr
    (leftCoverHomeomorph.surjective.pathConnectedSpace leftCoverHomeomorph.continuous)

private theorem rightSet_pathConnected : IsPathConnected rightSet := by
  let : PathConnectedSpace leftSet := isPathConnected_iff_pathConnectedSpace.mp leftSet_pathConnected
  exact isPathConnected_iff_pathConnectedSpace.mpr
    (coverReflection.surjective.pathConnectedSpace coverReflection.continuous)

private theorem stripIntersection_simplyConnected : SimplyConnectedSpace (leftSet ∩ rightSet : Set PantsInterior) := by
  let S : Set ℂ := {z | z.re < 1} ∩ {z | 0 < z.re}
  have hConv : Convex ℝ S := (convex_halfSpace_re_lt 1).inter (convex_halfSpace_re_gt 0)
  let : ContractibleSpace S := hConv.contractibleSpace ⟨(1 / 2 : ℂ), by norm_num [S]⟩
  have hValid (z : S) : z.val ≠ 0 ∧ z.val ≠ 1 := by
    constructor
    · intro he
      have h : 0 < z.val.re := z.property.2
      rw [he, Complex.zero_re] at h
      exact lt_irrefl _ h
    · intro he
      have h : z.val.re < 1 := z.property.1
      rw [he, Complex.one_re] at h
      exact lt_irrefl _ h
  let e : S ≃ₜ (leftSet ∩ rightSet : Set PantsInterior) := {
    toFun := fun z => ⟨⟨z.val, hValid z⟩, z.property⟩
    invFun := fun z => ⟨z.val.val, z.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_subtype_val.subtype_mk hValid).subtype_mk (fun z => z.property)
    continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk (fun z => z.property) }
  exact e.symm.toHomotopyEquiv.simplyConnectedSpace

private theorem stripIntersection_pathConnected : IsPathConnected (leftSet ∩ rightSet) := by
  let : SimplyConnectedSpace (leftSet ∩ rightSet : Set PantsInterior) := stripIntersection_simplyConnected
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

private theorem left_right_union : leftSet ∪ rightSet = univ := by
  ext z
  change z.val.re < 1 ∨ 0 < z.val.re ↔ _
  exact iff_of_true (if h : z.val.re < 1 then Or.inl h else Or.inr (by linarith)) (mem_univ z)

private theorem pantsInterior_pathConnected : PathConnectedSpace PantsInterior := by
  rw [pathConnectedSpace_iff_univ, ← left_right_union]
  exact leftSet_pathConnected.union rightSet_pathConnected
    ⟨midPoint, by norm_num [leftSet, rightSet, midPoint]⟩

open Hatcher.VanKampen in
private theorem pantsInterior_mid_properties : Group.FG (FundamentalGroup PantsInterior midPoint) ∧
    ¬IsCyclic (FundamentalGroup PantsInterior midPoint) := by
  classical
  let U : Fin 2 → Set PantsInterior := Fin.cases leftSet (fun _ => rightSet)
  have hAt (i : Fin 2) : midPoint ∈ U i := by
    induction i using Fin.cases with
    | zero => exact midLeft.property
    | succ i => exact midRight.property
  have hOpen (i : Fin 2) : IsOpen (U i) := by
    fin_cases i
    · exact isOpen_lt (Complex.continuous_re.comp continuous_subtype_val) continuous_const
    · exact isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)
  have hCover : univ ⊆ ⋃ i, U i := by
    rw [← left_right_union]
    exact union_subset (subset_iUnion U 0) (subset_iUnion U 1)
  have hInter (i j : Fin 2) : IsPathConnected (U i ∩ U j) := by
    fin_cases i <;> fin_cases j
    · change IsPathConnected (leftSet ∩ leftSet)
      rw [inter_self]
      exact leftSet_pathConnected
    · exact stripIntersection_pathConnected
    · exact inter_comm leftSet rightSet ▸ stripIntersection_pathConnected
    · change IsPathConnected (rightSet ∩ rightSet)
      rw [inter_self]
      exact rightSet_pathConnected
  let E (i : Fin 2) : CoverGroup U midPoint hAt i ≃* Multiplicative ℤ := by
    induction i using Fin.cases with
    | zero => exact left_mid_cyclic_equiv
    | succ i => exact right_mid_cyclic_equiv
  have hFG (i : Fin 2) : Group.FG (CoverGroup U midPoint hAt i) :=
    Group.fg_of_surjective (f := (E i).symm.toMonoidHom) (E i).symm.surjective
  have hChosen (i : Fin 2) : ∃ s : Finset (CoverGroup U midPoint hAt i),
      Subgroup.closure (s : Set (CoverGroup U midPoint hAt i)) = ⊤ := (hFG i).out
  choose s hs using hChosen
  let G := CoverFreeProduct U midPoint hAt
  let S : Set G := ⋃ i : Fin 2, ((Monoid.CoprodI.of : CoverGroup U midPoint hAt i →* G) '' (s i : Set _))
  have hFin : S.Finite := Set.finite_iUnion (fun i => (s i).finite_toSet.image _)
  have hAll (g : G) : g ∈ Subgroup.closure S := by
    induction g using Monoid.CoprodI.induction_on with
    | one => exact Subgroup.one_mem _
    | of i z =>
        have hSub : (s i : Set (CoverGroup U midPoint hAt i)) ⊆
            (Subgroup.closure S).comap (Monoid.CoprodI.of : CoverGroup U midPoint hAt i →* G) := by
          intro x hx
          exact Subgroup.subset_closure (mem_iUnion.mpr ⟨i, x, hx, rfl⟩)
        have hSub' : Subgroup.closure (s i : Set (CoverGroup U midPoint hAt i)) ≤
            (Subgroup.closure S).comap (Monoid.CoprodI.of : CoverGroup U midPoint hAt i →* G) :=
          (Subgroup.closure_le _).2 hSub
        exact hSub' (hs i ▸ Subgroup.mem_top z)
    | mul x y hx hy => exact Subgroup.mul_mem _ hx hy
  have hGen : Subgroup.closure S = ⊤ := eq_top_iff.mpr (fun g _ => hAll g)
  let : Group.FG G := Group.fg_iff.mpr ⟨S, hGen, hFin⟩
  refine ⟨Group.fg_of_surjective (coverMap_surjective U midPoint hOpen hCover hInter hAt), ?_⟩
  have hPath (i : Fin 2) : IsPathConnected (U i) := by
    fin_cases i
    · exact leftSet_pathConnected
    · exact rightSet_pathConnected
  let W := pushoutEquivFundamentalGroup U midPoint hOpen hCover hPath stripIntersection_pathConnected hAt
  let D := Multiplicative ℤ × Multiplicative ℤ
  let J (i : Fin 2) : Multiplicative ℤ →* D := Fin.cases (MonoidHom.inl _ _) (fun _ => MonoidHom.inr _ _) i
  let f (i : Fin 2) : CoverGroup U midPoint hAt i →* D := (J i).comp (E i).toMonoidHom
  let : SimplyConnectedSpace (U 0 ∩ U 1 : Set PantsInterior) := stripIntersection_simplyConnected
  have hf (i : Fin 2) : (f i).comp (binaryOverlapMaps U midPoint hAt i) = 1 := by
    apply MonoidHom.ext
    intro ω
    change f i (binaryOverlapMaps U midPoint hAt i ω) = 1
    have he : ω = 1 := Subsingleton.elim _ _
    rw [he, map_one, map_one]
  let B := Monoid.PushoutI.lift f 1 hf
  have hSurj : Function.Surjective B := by
    intro d
    let a := (E 0).symm d.1
    let b := (E 1).symm d.2
    refine ⟨Monoid.PushoutI.of 0 a * Monoid.PushoutI.of 1 b, ?_⟩
    rw [map_mul]
    dsimp only [B]
    rw [Monoid.PushoutI.lift_of, Monoid.PushoutI.lift_of]
    change ((E 0) a, (1 : Multiplicative ℤ)) * (1, (E 1) b) = d
    simp only [a, b, MulEquiv.apply_symm_apply]
    exact Prod.ext (mul_one _) (one_mul _)
  intro hCyclic
  let : IsCyclic (FundamentalGroup PantsInterior midPoint) := hCyclic
  apply not_isCyclic_prod_of_infinite_nontrivial (Multiplicative ℤ) (Multiplicative ℤ)
  exact isCyclic_of_surjective (B.comp W.symm.toMonoidHom) (hSurj.comp W.symm.surjective)

/-- The original twice-punctured plane has a finitely generated based fundamental group. -/
theorem pantsInterior_fundamentalGroup_fg (x : PantsInterior) : Group.FG (FundamentalGroup PantsInterior x) := by
  let : PathConnectedSpace PantsInterior := pantsInterior_pathConnected
  let : Group.FG (FundamentalGroup PantsInterior midPoint) := pantsInterior_mid_properties.1
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected midPoint x
  exact Group.fg_of_surjective (f := e.toMonoidHom) e.surjective

/-- The original twice-punctured plane has noncyclic based fundamental group. -/
theorem pantsInterior_fundamentalGroup_not_cyclic (x : PantsInterior) :
    ¬IsCyclic (FundamentalGroup PantsInterior x) := by
  let : PathConnectedSpace PantsInterior := pantsInterior_pathConnected
  exact fun h => pantsInterior_mid_properties.2
    ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected midPoint x).isCyclic.mpr h)

/-- The midpoint between the two punctures is a common basepoint for both meridians. -/
abbrev pantsInteriorBasepoint : PantsInterior := midPoint

/-- The based meridian of the zero puncture, included from the left half-plane. -/
def pantsInteriorLeftMeridian : FundamentalGroup PantsInterior pantsInteriorBasepoint :=
  FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(leftSet, PantsInterior)) midLeft
    (left_mid_cyclic_equiv.symm (Multiplicative.ofAdd (1 : ℤ)))

/-- The based meridian of the one puncture, included from the right half-plane. -/
def pantsInteriorRightMeridian : FundamentalGroup PantsInterior pantsInteriorBasepoint :=
  FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(rightSet, PantsInterior)) midRight
    (right_mid_cyclic_equiv.symm (Multiplicative.ofAdd (1 : ℤ)))

open Hatcher.VanKampen in
/-- The two genuine finite-puncture meridians generate the whole based fundamental group. -/
theorem pantsInterior_meridians_generate :
    Subgroup.closure {pantsInteriorLeftMeridian, pantsInteriorRightMeridian} = ⊤ := by
  let U : Fin 2 → Set PantsInterior := Fin.cases leftSet (fun _ => rightSet)
  have hAt (i : Fin 2) : midPoint ∈ U i := by
    induction i using Fin.cases with
    | zero => exact midLeft.property
    | succ i => exact midRight.property
  have hOpen (i : Fin 2) : IsOpen (U i) := by
    fin_cases i
    · exact isOpen_lt (Complex.continuous_re.comp continuous_subtype_val) continuous_const
    · exact isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)
  have hCover : univ ⊆ ⋃ i, U i := by
    rw [← left_right_union]
    exact union_subset (subset_iUnion U 0) (subset_iUnion U 1)
  have hInter (i j : Fin 2) : IsPathConnected (U i ∩ U j) := by
    fin_cases i <;> fin_cases j
    · change IsPathConnected (leftSet ∩ leftSet)
      rw [inter_self]
      exact leftSet_pathConnected
    · exact stripIntersection_pathConnected
    · exact inter_comm leftSet rightSet ▸ stripIntersection_pathConnected
    · change IsPathConnected (rightSet ∩ rightSet)
      rw [inter_self]
      exact rightSet_pathConnected
  let E (i : Fin 2) : CoverGroup U midPoint hAt i ≃* Multiplicative ℤ := by
    induction i using Fin.cases with
    | zero => exact left_mid_cyclic_equiv
    | succ i => exact right_mid_cyclic_equiv
  let a (i : Fin 2) : CoverGroup U midPoint hAt i := (E i).symm (Multiplicative.ofAdd 1)
  let f := coverMap U midPoint hAt
  let T := Subgroup.closure {pantsInteriorLeftMeridian, pantsInteriorRightMeridian}
  have hMeridian (i : Fin 2) : f (Monoid.CoprodI.of (a i)) ∈ T := by
    apply Subgroup.subset_closure
    simp only [f, coverMap, Monoid.CoprodI.lift_of]
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hAll (i : Fin 2) (w : CoverGroup U midPoint hAt i) :
      w = (a i) ^ (Multiplicative.toAdd (E i w)) := by
    apply (E i).injective
    rw [map_zpow]
    change E i w = (E i ((E i).symm _)) ^ _
    rw [MulEquiv.apply_symm_apply]
    apply Multiplicative.toAdd.injective
    rw [toAdd_zpow, zsmul_eq_mul]
    change (E i w).toAdd = (E i w).toAdd * 1
    rw [mul_one]
  apply eq_top_iff.mpr
  intro g hg
  clear hg
  obtain ⟨w, hw⟩ := coverMap_surjective U midPoint hOpen hCover hInter hAt g
  rw [← hw]
  clear hw g
  change f w ∈ T
  induction w using Monoid.CoprodI.induction_on with
  | one => simpa only [map_one] using T.one_mem
  | of i w =>
    rw [hAll i w, map_zpow, map_zpow]
    exact T.zpow_mem (hMeridian i) _
  | mul x y hx hy =>
    rw [map_mul]
    exact T.mul_mem hx hy

open Hatcher.VanKampen in
/-- The named meridians have no relations: arbitrary group elements extend
to a homomorphism from the actual based fundamental group. -/
theorem exists_pantsInterior_hom_on_meridians {G : Type*} [Group G] (a b : G) :
    ∃ f : FundamentalGroup PantsInterior pantsInteriorBasepoint →* G,
      f pantsInteriorLeftMeridian = a ∧ f pantsInteriorRightMeridian = b := by
  let U : Fin 2 → Set PantsInterior := Fin.cases leftSet (fun _ => rightSet)
  have hAt (i : Fin 2) : midPoint ∈ U i := by
    induction i using Fin.cases with
    | zero => exact midLeft.property
    | succ i => exact midRight.property
  have hOpen (i : Fin 2) : IsOpen (U i) := by
    fin_cases i
    · exact isOpen_lt (Complex.continuous_re.comp continuous_subtype_val) continuous_const
    · exact isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)
  have hCover : univ ⊆ ⋃ i, U i := by
    rw [← left_right_union]
    exact union_subset (subset_iUnion U 0) (subset_iUnion U 1)
  have hPath (i : Fin 2) : IsPathConnected (U i) := by
    fin_cases i
    · exact leftSet_pathConnected
    · exact rightSet_pathConnected
  let E (i : Fin 2) : CoverGroup U midPoint hAt i ≃* Multiplicative ℤ := by
    induction i using Fin.cases with
    | zero => exact left_mid_cyclic_equiv
    | succ i => exact right_mid_cyclic_equiv
  let z (i : Fin 2) : G := Fin.cases a (fun _ => b) i
  let powHom (g : G) : Multiplicative ℤ →* G :=
    { toFun := fun n => g ^ n.toAdd
      map_one' := zpow_zero _
      map_mul' := fun n m => zpow_add _ n.toAdd m.toAdd }
  let f (i : Fin 2) := (powHom (z i)).comp (E i).toMonoidHom
  let : SimplyConnectedSpace (U 0 ∩ U 1 : Set PantsInterior) := stripIntersection_simplyConnected
  have hf (i : Fin 2) : (f i).comp (binaryOverlapMaps U midPoint hAt i) = 1 := by
    apply MonoidHom.ext
    intro ω
    change f i (binaryOverlapMaps U midPoint hAt i ω) = 1
    have he : ω = 1 := Subsingleton.elim _ _
    rw [he, map_one, map_one]
  let B := Monoid.PushoutI.lift f 1 hf
  let W := pushoutEquivFundamentalGroup U midPoint hOpen hCover hPath stripIntersection_pathConnected hAt
  let w (i : Fin 2) := (E i).symm (Multiplicative.ofAdd (1 : ℤ))
  have hL : W (Monoid.PushoutI.of 0 (w 0)) = pantsInteriorLeftMeridian := by
    exact pushoutEquivFundamentalGroup_of U midPoint hOpen hCover hPath stripIntersection_pathConnected hAt 0 (w 0)
  have hR : W (Monoid.PushoutI.of 1 (w 1)) = pantsInteriorRightMeridian := by
    exact pushoutEquivFundamentalGroup_of U midPoint hOpen hCover hPath stripIntersection_pathConnected hAt 1 (w 1)
  have hB (i : Fin 2) : B (Monoid.PushoutI.of i (w i)) = z i := by
    dsimp only [B]
    rw [Monoid.PushoutI.lift_of]
    change (z i) ^ ((E i) ((E i).symm (Multiplicative.ofAdd 1))).toAdd = _
    rw [MulEquiv.apply_symm_apply]
    exact zpow_one _
  refine ⟨B.comp W.symm.toMonoidHom, ?_, ?_⟩
  · rw [← hL, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    exact hB 0
  · rw [← hR, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    exact hB 1

theorem pantsInterior_meridians_noncommute :
    ¬ Commute pantsInteriorLeftMeridian pantsInteriorRightMeridian := by
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  obtain ⟨f, hA,hB⟩ := exists_pantsInterior_hom_on_meridians a b
  intro h
  have he := h.map f
  rw [hA,hB] at he
  have h0 := congrArg (fun g : Equiv.Perm (Fin 3) => g 0) he.eq
  change (1 : Fin 3) = 2 at h0
  contradiction

#print axioms pantsInterior_meridians_generate
#print axioms exists_pantsInterior_hom_on_meridians
#print axioms pantsInterior_meridians_noncommute


private def puncturedScale (c : ℂ) (hc : c ≠ 0) : PuncturedComplex ≃ₜ PuncturedComplex :=
  (Homeomorph.mulLeft₀ c hc).subtype (by
    intro z
    change z ≠ 0 ↔ c * z ≠ 0
    exact ⟨mul_ne_zero hc,fun h hz => h (by rw [hz,mul_zero])⟩)

/-- A cyclic generator remains a generator after a genuine chart and basepoint change. -/
private theorem cyclic_coordinates_of_generator {X : Type*} [TopologicalSpace X]
    {x : X} (E F : FundamentalGroup X x ≃* Multiplicative ℤ) :
    let t := F.symm (Multiplicative.ofAdd (1 : ℤ))
    t = E.symm (Multiplicative.ofAdd (1 : ℤ)) ∨
      t = (E.symm (Multiplicative.ofAdd (1 : ℤ)))⁻¹ := by
  dsimp only
  let t := F.symm (Multiplicative.ofAdd (1 : ℤ))
  let u := E.symm (Multiplicative.ofAdd (1 : ℤ))
  let n := (F u).toAdd
  have hPow : t ^ n = u := by
    apply F.injective
    simp [t,n,← ofAdd_zsmul]
  have he := congrArg (fun v => (E v).toAdd) hPow
  have hMul : n * (E t).toAdd = 1 := by
    simpa [map_zpow,u,zsmul_eq_mul] using he
  have hu : IsUnit (E t).toAdd :=
    isUnit_of_dvd_one ⟨n,by simpa [mul_comm] using hMul.symm⟩
  rcases Int.isUnit_iff.mp hu with hp | hm
  · left
    apply E.injective
    exact Multiplicative.toAdd.injective (by simpa using hp)
  · right
    apply E.injective
    exact Multiplicative.toAdd.injective (by simpa using hm)

private theorem based_loop_in_chart {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} (E : FundamentalGroup X x ≃* Multiplicative ℤ)
    (e : PuncturedComplex ≃ₜ X) (i : C(X,Y)) (p : Path x (e nonzeroOne)) :
    let α := p.map i.continuous
    let γ := ((includeLoop (WP.CircleLift.turnLoop 1)).map e.continuous).map i.continuous
    let m := FundamentalGroup.map i x (E.symm (Multiplicative.ofAdd (1 : ℤ)))
    FundamentalGroup.fromPath ⟦α.trans (γ.trans α.symm)⟧ = m ∨
      FundamentalGroup.fromPath ⟦α.trans (γ.trans α.symm)⟧ = m⁻¹ := by
  let f : C(PuncturedComplex,X) := ⟨e,e.continuous⟩
  let A := MulEquiv.ofBijective (FundamentalGroup.map f nonzeroOne)
    (pi1_map_homeomorph_bijective e nonzeroOne)
  let baseIso : CategoryTheory.Iso (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk (e nonzeroOne)) :=
    (CategoryTheory.Groupoid.isoEquivHom ..).symm (Path.Homotopic.Quotient.mk p)
  let B := FundamentalGroup.fundamentalGroupMulEquivOfPath p
  let F := B.trans (A.symm.trans puncturedFundamentalGroupEquiv)
  let g := (includeLoop (WP.CircleLift.turnLoop 1)).map e.continuous
  have ht : F.symm (Multiplicative.ofAdd (1 : ℤ)) =
      FundamentalGroup.fromPath ⟦p.trans (g.trans p.symm)⟧ := by
    change B.symm (FundamentalGroup.fromPath ⟦g⟧) = _
    change baseIso.conj.symm (FundamentalGroup.fromPath ⟦g⟧) = _
    have hI : baseIso.conj.symm (FundamentalGroup.fromPath ⟦g⟧) =
        baseIso.symm.conj (FundamentalGroup.fromPath ⟦g⟧) := by
      apply baseIso.conj.injective
      rw [MulEquiv.apply_symm_apply, CategoryTheory.Iso.self_symm_conj]
    rw [hI, CategoryTheory.Iso.conj_apply]
    rfl
  have hn := cyclic_coordinates_of_generator E F
  dsimp only at hn
  rw [ht] at hn
  have hMap : FundamentalGroup.map i x (FundamentalGroup.fromPath ⟦p.trans (g.trans p.symm)⟧) =
      FundamentalGroup.fromPath ⟦(p.map i.continuous).trans
        ((g.map i.continuous).trans (p.map i.continuous).symm)⟧ := by
    change Path.Homotopic.Quotient.mk ((p.trans (g.trans p.symm)).map i.continuous) = _
    rw [Path.map_trans,Path.map_trans,Path.map_symm]
    rfl
  rcases hn with h | h
  · left
    simpa only [hMap] using congrArg (FundamentalGroup.map i x) h
  · right
    simpa only [hMap,map_inv] using congrArg (FundamentalGroup.map i x) h

private theorem small_left_chart (r : ℝ) (hr : 0 < r) :
    ∃ e : PuncturedComplex ≃ₜ leftSet,
      ∀ t : unitInterval, dist ((e (includeLoop (WP.CircleLift.turnLoop 1) t)).val.val) 0 < r := by
  let f : ℂ → ℂ := fun z => (leftPlaneHomeomorph z).val
  have hf : Continuous f := continuous_subtype_val.comp leftPlaneHomeomorph.continuous
  have h0 : f 0 = 0 := congrArg Subtype.val leftPlaneHomeomorph_zero
  obtain ⟨δ,hδ,hmap⟩ := Metric.continuousAt_iff.mp hf.continuousAt r hr
  let c : ℂ := (δ / 2 : ℝ)
  have hc : c ≠ 0 := by change ((δ / 2 : ℝ) : ℂ) ≠ 0; exact_mod_cast (half_pos hδ).ne'
  let e := (puncturedScale c hc).trans leftCoverHomeomorph
  refine ⟨e,fun t => ?_⟩
  let w := includeLoop (WP.CircleLift.turnLoop 1) t
  have hw : ‖w.val‖ = 1 := by
    change ‖((WP.CircleLift.turnLoop 1 t : Circle) : ℂ)‖ = 1
    exact Circle.norm_coe _
  have hd : dist (c * w.val) 0 < δ := by
    rw [dist_zero_right,norm_mul,hw,mul_one]
    change ‖((δ / 2 : ℝ) : ℂ)‖ < δ
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  change dist (f (c * w.val)) 0 < r
  simpa only [h0] using hmap hd

/-- A genuine representative of either of the two fixed meridians, up to
orientation, runs entirely inside any prescribed neighborhood of that puncture. -/
theorem pantsInterior_meridian_in_small_end (j : Fin 2) (r : ℝ) (hr : 0 < r) :
    ∃ (z : PantsInterior) (α : Path pantsInteriorBasepoint z) (γ : Path z z),
    (∀ t, dist (γ t).val (if j = 0 then (0 : ℂ) else 1) < r) ∧
    let m := if j = 0 then pantsInteriorLeftMeridian else pantsInteriorRightMeridian
    FundamentalGroup.fromPath ⟦α.trans (γ.trans α.symm)⟧ = m ∨
      FundamentalGroup.fromPath ⟦α.trans (γ.trans α.symm)⟧ = m⁻¹ := by
  obtain ⟨e,he⟩ := small_left_chart r hr
  fin_cases j
  · let i : C(leftSet,PantsInterior) := ⟨Subtype.val,continuous_subtype_val⟩
    letI : PathConnectedSpace leftSet := isPathConnected_iff_pathConnectedSpace.mp leftSet_pathConnected
    let p := PathConnectedSpace.somePath midLeft (e nonzeroOne)
    refine ⟨_,p.map i.continuous,((includeLoop (WP.CircleLift.turnLoop 1)).map e.continuous).map i.continuous,?_,?_⟩
    · exact he
    · exact based_loop_in_chart left_mid_cyclic_equiv e i p
  · let e' := e.trans coverReflection
    let i : C(rightSet,PantsInterior) := ⟨Subtype.val,continuous_subtype_val⟩
    letI : PathConnectedSpace rightSet := isPathConnected_iff_pathConnectedSpace.mp rightSet_pathConnected
    let p := PathConnectedSpace.somePath midRight (e' nonzeroOne)
    refine ⟨_,p.map i.continuous,((includeLoop (WP.CircleLift.turnLoop 1)).map e'.continuous).map i.continuous,?_,?_⟩
    · intro t
      change dist (1 - ((e (includeLoop (WP.CircleLift.turnLoop 1) t)).val.val : ℂ)) 1 < r
      rw [dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg, ← dist_zero_right]
      exact he t
    · exact based_loop_in_chart right_mid_cyclic_equiv e' i p

#print axioms pantsInterior_meridian_in_small_end

end WP.V5.Spectral.Classical
