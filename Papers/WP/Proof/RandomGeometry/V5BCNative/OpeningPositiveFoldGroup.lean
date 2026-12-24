import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningPositiveFoldSectors
import Papers.WP.Proof.Geometry.CoherentSL.Lift
import Papers.WP.Proof.Local.Representation.Chabauty
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Topology.Algebra.OpenSubgroup

/-! The literal normalized degree-one fold group is an actual discrete
torsion-free surface group. All sides are the ones of the common old
development and the exact target replacement of Appendix O. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane MatrixGroups Classical

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Brownian.BC.Geometry WP.V5.CuspOpening

/-- Evaluate every old terminal fold using its actual matrix, replacing
only the distinguished target fold by its positive version. -/
def openingFoldHom {t : FiniteTree} (D : DevelopingAtlas (.inl t)) (d : ℝ) :
    FreeGroup (OpeningFoldIndex t) →* PSL2 := FreeGroup.lift (openingFoldGenerator D d)

/-- The literal product of the signed developed fold pairings. -/
def openingFoldWord {t : FiniteTree} (D : DevelopingAtlas (.inl t)) (d : ℝ)
    (l : List (OpeningFoldIndex t × Bool)) : PSL2 :=
  (l.map (openingFoldLetter D d)).prod

private theorem openingFoldHom_mk {t : FiniteTree} (D : DevelopingAtlas (.inl t)) (d : ℝ)
    (l : List (OpeningFoldIndex t × Bool)) :
    openingFoldHom D d (FreeGroup.mk l) = openingFoldWord D d l := by
  unfold openingFoldHom openingFoldWord
  rw [FreeGroup.lift_mk]
  congr 1
  apply List.map_congr_left
  rintro ⟨v,s⟩ _
  cases s <;> rfl

/-- Free-word reduction leaves the actual opening holonomy unchanged. -/
theorem openingFoldHom_toWord {t : FiniteTree} (D : DevelopingAtlas (.inl t)) (d : ℝ)
    (x : FreeGroup (OpeningFoldIndex t)) : openingFoldHom D d x = openingFoldWord D d x.toWord := by
  rw [←FreeGroup.mk_toWord (x:=x),openingFoldHom_mk,FreeGroup.toWord_mk,FreeGroup.reduce_toWord]

/-- Every nonempty reduced word takes each open subset of the physical
chamber into the exterior of its first letter. -/
theorem opening_reduced_word_leaves_open_chamber {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    {d : ℝ} (hd : 0 ≤ d) {U : Set ℍ} (hU : IsOpen U)
    (hDis : ∀ v s, Disjoint U (openingFoldExterior D d v s))
    (p : OpeningFoldIndex t × Bool) (l : List (OpeningFoldIndex t × Bool))
    (h : FreeGroup.IsReduced (p::l)) {z : ℍ} (hz : z ∈ U) :
    openingFoldWord D d (p::l) • z ∈ openingFoldExterior D d p.1 p.2 := by
  induction l generalizing p with
  | nil =>
    simp only [openingFoldWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    exact opening_fold_letter_moves_open_set D d p.1 p.2 hU hz (hDis p.1 (!p.2))
  | cons q l ih =>
    obtain ⟨hRel,hTail⟩ := FreeGroup.isReduced_cons_cons.mp h
    have hSep : q ≠ (p.1,!p.2) := by
      intro hEq
      have hSame : p.1 = q.1 := (congrArg Prod.fst hEq).symm
      have hs := (hRel hSame).trans (congrArg Prod.snd hEq)
      cases hp : p.2 <;> simp [hp] at hs
    have hw := ih q hTail
    change (openingFoldLetter D d p * openingFoldWord D d (q::l)) • z ∈ _
    rw [mul_smul]
    exact opening_fold_letter_moves_open_set D d p.1 p.2 (isOpen_openingFoldExterior D d q.1 q.2)
      hw (pairwise_openingFoldExterior D hd hSep)

/-- The first letter determines the actual exterior visited from the
normalized central root region. -/
theorem opening_reduced_word_in_exterior {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    {d : ℝ} (hd : 0 ≤ d) (p : OpeningFoldIndex t × Bool)
    (l : List (OpeningFoldIndex t × Bool)) (h : FreeGroup.IsReduced (p::l))
    {z : ℍ} (hz : z ∈ openingFoldBaseRegion) :
    openingFoldWord D d (p::l) • z ∈ openingFoldExterior D d p.1 p.2 :=
  opening_reduced_word_leaves_open_chamber D hd isOpen_openingFoldBaseRegion
    (opening_fold_base_disjoint_exterior D hd) p l h hz

/-- No nonidentity word returns any point of the open central root
region to that region, in the original normalized H² coordinates. -/
theorem opening_nontrivial_fold_leaves_base_region {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    {d : ℝ} (hd : 0 ≤ d) (x : FreeGroup (OpeningFoldIndex t)) (hx : x ≠ 1)
    {z : ℍ} (hz : z ∈ openingFoldBaseRegion) :
    openingFoldHom D d x • z ∉ openingFoldBaseRegion := by
  rw [openingFoldHom_toWord]
  have hr := FreeGroup.isReduced_toWord (x:=x)
  have hn : x.toWord ≠ [] := mt FreeGroup.toWord_eq_nil_iff.mp hx
  cases he : x.toWord with
  | nil => exact (hn he).elim
  | cons p l =>
    rw [he] at hr
    exact fun h => disjoint_left.mp (opening_fold_base_disjoint_exterior D hd p.1 p.2) h
      (opening_reduced_word_in_exterior D hd p l hr hz)

private def openingFoldBasePoint : ℍ := ⟨⟨(1/2:ℝ),1⟩,by norm_num⟩

private theorem openingFoldBasePoint_mem : openingFoldBasePoint ∈ openingFoldBaseRegion := by
  change (0:ℝ) < 1/2 ∧ (1/2:ℝ)<1 ∧ (1/2:ℝ)<(1/2:ℝ)^2+1^2
  norm_num

theorem openingFoldHom_injective {t : FiniteTree} (D : DevelopingAtlas (.inl t)) {d : ℝ}
    (hd : 0 ≤ d) : Function.Injective (openingFoldHom D d) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  by_contra h
  apply opening_nontrivial_fold_leaves_base_region D hd x h openingFoldBasePoint_mem
  rw [hx,one_smul]
  exact openingFoldBasePoint_mem

theorem openingFoldGroup_discrete {t : FiniteTree} (D : DevelopingAtlas (.inl t)) {d : ℝ}
    (hd : 0 ≤ d) : DiscreteTopology (openingFoldHom D d).range := by
  let f : (openingFoldHom D d).range → ℍ := fun a => (a:PSL2) • openingFoldBasePoint
  have hF : Continuous f := by fun_prop
  have he : f ⁻¹' openingFoldBaseRegion = {1} := by
    ext a
    constructor
    · intro ha
      obtain ⟨x,hx⟩ := a.property
      by_cases hx₁ : x=1
      · apply Subtype.ext
        change (a:PSL2) = 1
        simpa only [hx₁,map_one] using hx.symm
      · exfalso
        apply opening_nontrivial_fold_leaves_base_region D hd x hx₁ openingFoldBasePoint_mem
        rw [hx]
        exact ha
    · rintro rfl
      change (1:PSL2) • openingFoldBasePoint ∈ openingFoldBaseRegion
      simpa only [one_smul] using openingFoldBasePoint_mem
  apply discreteTopology_of_isOpen_singleton_one
  rw [←he]
  exact isOpen_openingFoldBaseRegion.preimage hF

theorem openingFoldGroup_torsionFree {t : FiniteTree} (D : DevelopingAtlas (.inl t)) {d : ℝ}
    (hd : 0 ≤ d) : WP.V5.Local.TorsionFree (openingFoldHom D d).range := by
  intro a m hm ha
  obtain ⟨x,hx⟩ := a.property
  have hp : openingFoldHom D d (x^m) = 1 := by
    rw [map_pow,hx]
    exact congrArg Subtype.val ha
  have hxp : x^m = 1 := openingFoldHom_injective D hd (hp.trans (map_one _).symm)
  have hx₁ : x=1 := (pow_eq_one_iff_left (Nat.ne_of_gt hm)).mp hxp
  apply Subtype.ext
  change (a:PSL2)=1
  simpa only [hx₁,map_one] using hx.symm

/-- The positive normalized degree-one group exists on the literal
developed fold matrices. The convex core and original WP readout use
this group and are further geometric properties. -/
def openingFoldSurfaceGroup {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (d : ℝ) (hd : 0 ≤ d) : SurfaceGroup := by
  let _ := openingFoldGroup_discrete D hd
  let S : ClosedSubgroup PSL2 :=
    { toSubgroup := (openingFoldHom D d).range
      isClosed' := Subgroup.isClosed_of_discreteTopology }
  exact ⟨⟨S⟩,openingFoldGroup_discrete D hd,openingFoldGroup_torsionFree D hd⟩

theorem openingFoldSurfaceGroup_group {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (d : ℝ) (hd : 0 ≤ d) : (openingFoldSurfaceGroup D d hd).val.group =
      (openingFoldHom D d).range := rfl

/-- Zero opening leaves each actual fold unchanged in the root frame. -/
theorem openingFoldGenerator_zero {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (v : OpeningFoldIndex t) : openingFoldGenerator D 0 v = foldGenerator D v.val := by
  have hM : openingMatrix (0:ℝ) = leafTranslationSL := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [openingMatrix,leafTranslationSL]
  unfold openingFoldGenerator
  by_cases h : v.val = rootVertex _
  · rw [ite_eq_left h,hM,h,foldGenerator,D.root_chart,one_mul,inv_one,mul_one]
    rfl
  · exact ite_eq_right h

/-- At zero strength, this very family recovers the original concrete
old atlas holonomy, with the same root normalization. -/
theorem openingFoldGroup_zero_eq_old_holonomy {t : FiniteTree}
    (D : DevelopingAtlas (.inl t)) : (openingFoldHom D 0).range = holonomyGroup D := by
  rw [openingFoldHom,FreeGroup.range_lift_eq_closure,holonomyGroup]
  congr 1
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨v.val,v.property,openingFoldGenerator_zero D v⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨⟨v,hv⟩,openingFoldGenerator_zero D ⟨v,hv⟩⟩

/-- The original finite holonomy has a coherent real lift. Lift each free
generator and transport the resulting homomorphism through the proved fold
presentation at zero opening. -/
theorem exists_finite_holonomy_lift {t : FiniteTree} (D : DevelopingAtlas (.inl t)) :
    ∃ σ : holonomyGroup D →* SL(2, ℝ), ∀ a : holonomyGroup D,
      (QuotientGroup.mk (σ a) : PSL2) = (a : PSL2) := by
  let e : FreeGroup (OpeningFoldIndex t) ≃* holonomyGroup D :=
    (MonoidHom.ofInjective (openingFoldHom_injective D (show (0 : ℝ) ≤ 0 from le_rfl))).trans
      (MulEquiv.subgroupCongr (openingFoldGroup_zero_eq_old_holonomy D))
  let liftWord : FreeGroup (OpeningFoldIndex t) →* SL(2, ℝ) :=
    FreeGroup.lift fun i => Quotient.out (openingFoldGenerator D 0 i)
  let projection : SL(2, ℝ) →* PSL2 := QuotientGroup.mk' _
  have hWord : projection.comp liftWord = openingFoldHom D 0 := by
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply, liftWord, openingFoldHom, FreeGroup.lift_apply_of]
    exact Quotient.out_eq (openingFoldGenerator D 0 i)
  refine ⟨liftWord.comp e.symm.toMonoidHom, fun a => ?_⟩
  change (projection.comp liftWord) (e.symm a) = (a : PSL2)
  rw [hWord]
  change (e (e.symm a) : PSL2) = (a : PSL2)
  rw [e.apply_symm_apply]

/-- The lift of the atlas itself, with the same choice proposition used by the
general coherent-lift construction. -/
def finiteAtlasLift {t : FiniteTree} (D : DevelopingAtlas (.inl t)) (H : HolonomyRegularity D) :
    SL2Lift (Deck (actualGroup D H)) :=
  let hlift := exists_finite_holonomy_lift D
  WP.V5.Stage1.CoherentLift.liftFromHom _ hlift.choose hlift.choose_spec

end WP.V5.Brownian.BC.OpeningHead
