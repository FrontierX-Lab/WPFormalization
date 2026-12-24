import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneExceptionalSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualClosedMarkLogarithmicChart
import Papers.WP.Proof.AlgebraicGeometry.ActualLogarithmicInclusionCoefficient

/-! The actual canonical inclusion in the finite logarithmic frames.
It is injective, and all its local coefficients vanish at every marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

open ArbitraryLogarithmic WP.Geometry.Prestable

variable {K : Type} [Field K] {g n k d e : ℕ}
    (F : StableMarkedCurveFamily (pt K) g n)
local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase F
local notation "q" => F.prestable.projection
local notation "X" => F.prestable.curve

local notation "nv" => actualZariskiLinePowerSections_nonvanishing (opens F) (units F)
local notation "O" => opens F
local notation "U" => units F
local notation "W₀" => W (opens F)
local notation "res" => openCoefficientRestriction

variable (p : pt K ⟶ F.prestable.curve) {m : ℕ} {V T : F.prestable.curve.Opens}
    {i j : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase F).size}

def logFrameIso : actualStableMarkedLogarithmicTwist F (canonical F) ≅ power F 1 := by
  let e := actualRankOneCoordinatesIso O (A).frame (A).covers
  have h : (fun i j => U i j) = fun i j => U i j ^ (1 : ℕ) :=
    funext fun i => funext fun j => (pow_one _).symm
  exact e ≪≫ eqToIso (congrArg (actualZariskiGluedLine O) h)

def includeCanonical : canonical F ⟶ power F 1 :=
  actualStableMarkedLogarithmicTwist_inclusion F (canonical F) ≫ (logFrameIso F).hom

set_option maxHeartbeats 1600000 in
-- Compute in a simultaneous affine refinement of both frames and the marking ideal.
theorem canonical_chart (h : V ≤ O i) {x : X} (hx : x ∈ V) :
    ∃ (D : (X).Opens) (_ : x ∈ D) (k : D ≤ V),
      Function.Injective ((includeCanonical F).app D) ∧
      ∀ (l : Fin n) (s : Γ(canonical F,D)), (F.prestable.marks l).app D
        (coord F 1 (k.trans h) ((includeCanonical F).app D s)) = 0 := by
  obtain ⟨W,hxW,⟨e⟩⟩ := actualStableCanonicalModuleLine_rankOneFrames_arbitraryBase F x
  obtain ⟨D,t,hxD,hd,ht,hr,_⟩ := actualStableClosedMark_logarithmicChart F x
    (Subsingleton.elim _ _) (show x ∈ V ⊓ W from ⟨hx,hxW⟩)
  let k : D.val ≤ V := hd.trans inf_le_left
  let f := actualOpenFrameSections (actualOpenFrame_ofScheme e) (hd.trans inf_le_right)
  let b := ((WP.Geometry.SectionConormal.sections D.val).mapIso (logFrameIso F)).toLinearEquiv
  let v := coord F 1 (k.trans h)
  obtain ⟨u,hu,he⟩ := actualLogarithmicInclusion_coefficient F D t ht hr (canonical F)
    f (b ≪≫ₗ v)
  have hs (z : Γ(canonical F,D.val)) :
      v ((includeCanonical F).app D.val z) = u * (t * f z) := he z
  refine ⟨D.val,hxD,k,?_,?_⟩
  · intro z w hz
    have hh := congrArg v hz
    rw [hs, hs] at hh
    have hl := (isRightRegular_iff_mem_nonZeroDivisorsRight.mpr hr).left_of_commute
      (fun _ => Commute.all _ _)
    exact f.injective (hl (hu.mul_left_cancel hh))
  · intro l s
    have hm : t ∈ (F.prestable.marks l).ker.ideal D := by
      have hl : actualStableMarkingDivisorIdeal F ≤ (F.prestable.marks l).ker := by
        rw [actualStableMarkingDivisorIdeal_eq_iInf]
        exact iInf_le _ l
      apply Scheme.IdealSheafData.ideal_mono hl D
      rw [ht]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [Scheme.Hom.ker_apply] at hm
    change (F.prestable.marks l).app D.val t = 0 at hm
    change (F.prestable.marks l).app D.val (v ((includeCanonical F).app D.val s)) = 0
    rw [hs, map_mul, map_mul, hm, zero_mul, mul_zero]

theorem canonical_inj (V : (X).Opens) :
    Function.Injective ((includeCanonical F).app V) := by
  intro x y h
  have hl (z : V) : ∃ D : (X).Opens, z.val ∈ D ∧ D ≤ V ∧
      Function.Injective ((includeCanonical F).app D) := by
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp ((A).covers.symm ▸ Opens.mem_top z.val)
    obtain ⟨D,hz,hd,hf,_⟩ := canonical_chart F (i := i) (V := V ⊓ O i)
      inf_le_right (x := z.val) ⟨z.property,hi⟩
    exact ⟨D,hz,hd.trans inf_le_left,hf⟩
  choose D hd hb hj using hl
  let G := (affineGroundModuleSheafFunctor q).obj (canonical F)
  have hc : V ≤ iSup D := fun z hz => Opens.mem_iSup.mpr ⟨⟨z,hz⟩,hd _⟩
  apply G.eq_of_locally_eq' D V (fun i => homOfLE (hb i)) hc
  intro i
  apply hj i
  change (includeCanonical F).app _ (openModuleRestriction _ (hb i) x) =
    (includeCanonical F).app _ (openModuleRestriction _ (hb i) y)
  have he (z : Γ(canonical F,V)) :
      (includeCanonical F).app _ (openModuleRestriction _ (hb i) z) =
        openModuleRestriction _ (hb i) ((includeCanonical F).app V z) :=
    PresheafOfModules.naturality_apply (includeCanonical F).val (homOfLE (hb i)).op z
  rw [he, he, h]

theorem include_ne_zero (b : pointed F p e ⟶ canonical F) (hb : b ≠ 0) :
    b ≫ includeCanonical F ≠ 0 := by
  intro h
  apply hb
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply canonical_inj F W.unop
  change (b ≫ includeCanonical F).app W.unop z = (includeCanonical F).app W.unop 0
  rw [h,map_zero]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
