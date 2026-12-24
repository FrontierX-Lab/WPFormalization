import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineOpenPowerMultiplication
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineModuleCechNativeH1
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenCechDifferenceFromH1

/-! Extension of two-open differences on the nonvanishing open of a line section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} {ι R : Type} [CommRing R]
    (p : X ⟶ Spec (CommRingCat.of R)) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev P (d : ℕ) := actualZariskiGluedLine O (fun i j => u i j ^ d)
private abbrev res {V W : X.Opens} (h : W ≤ V) := openCoefficientRestriction (X := X) h
private abbrev M (d : ℕ) {V W : X.Opens} (h : W ≤ V) := openModuleRestriction (P O u d) h

set_option maxHeartbeats 1800000 in
-- The actual section ratios glue across the chosen frames of the power.
/-- A nonvanishing section trivializes its line on every subopen. -/
theorem actualZariskiLinePowerSection_scalar_bijective (hO : iSup O = ⊤)
    (hu : ∀ i j, IsUnit (u i j)) {d : ℕ} (s : actualZariskiLinePowerSections O u d)
    {V : X.Opens} (hV : V ≤ actualZariskiLinePowerSections_nonvanishing O u s) :
    Function.Bijective (fun b : Γ(X, V) => b • M O u d (le_top : V ≤ ⊤) s) := by
  let W (i : ι) := V ⊓ O i
  have hW : V ≤ iSup W := by simp only [W, ← inf_iSup_eq, hO, inf_top_eq, le_refl]
  let t := M O u d (le_top : V ≤ ⊤) s
  have ht : ∀ i, IsUnit (t.val i) :=
    actualZariskiLineOpenPowerSection_coefficients_are_units_on_nonvanishing O u hu s hV
  constructor
  · intro a b hab
    apply X.sheaf.eq_of_locally_eq' W V (fun i => homOfLE (inf_le_left : W i ≤ V)) hW
    intro i
    apply (ht i).mul_right_cancel
    exact congrArg (fun r : Γ(P O u d, V) => r.val i) hab
  · intro a
    let v (i : ι) : Γ(X, W i) := a.val i * ↑((ht i).unit⁻¹)
    have hv (i : ι) : v i * t.val i = a.val i := by
      dsimp only [v]
      rw [mul_assoc, (ht i).val_inv_mul, mul_one]
    have compat : TopCat.Presheaf.IsCompatible X.presheaf W v := by
      intro i j
      let ri := res (inf_le_inf_left V (inf_le_left : O i ⊓ O j ≤ O i))
      let rj := res (inf_le_inf_left V (inf_le_right : O i ⊓ O j ≤ O j))
      let r := res (inf_le_right : V ⊓ (O i ⊓ O j) ≤ O i ⊓ O j)
      have ha : ri (a.val i) = r (u i j ^ d) * rj (a.val j) := a.property i j
      have ht' : ri (t.val i) = r (u i j ^ d) * rj (t.val j) := t.property i j
      have he : ri (v i) = rj (v j) := by
        apply ((ht i).map ri).mul_right_cancel
        rw [← map_mul ri, hv, ha, ← hv j, ht', map_mul rj]
        ac_rfl
      let k : W i ⊓ W j ≤ V ⊓ (O i ⊓ O j) :=
        le_inf (inf_le_left.trans inf_le_left)
          (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
      have hh := congrArg (res k) he
      change res (inf_le_left : W i ⊓ W j ≤ W i) (v i) =
        res (inf_le_right : W i ⊓ W j ≤ W j) (v j)
      simpa only [ri, rj, res, ← RingHom.comp_apply, ← openCoefficientRestriction_trans] using hh
    obtain ⟨b,hb,_⟩ := X.sheaf.existsUnique_gluing' W V
      (fun i => homOfLE (inf_le_left : W i ≤ V)) hW v compat
    refine ⟨b, Subtype.ext (funext fun i => ?_)⟩
    change res (inf_le_left : W i ≤ V) b * t.val i = a.val i
    rw [← hv]
    exact congrArg (· * t.val i) (hb i)

set_option maxHeartbeats 1850000 in
-- The two corrections are divided by the original section only on its nonvanishing locus.
include p in
/-- Any regular overlap difference on a two-open cover splits on the
nonvanishing open of a global section of a line with zero first cohomology. -/
theorem actualZariskiLinePowerSection_split_on_nonvanishing
    (hO : iSup O = ⊤) (hu : ∀ i j, IsUnit (u i j)) {d : ℕ}
    (s : actualZariskiLinePowerSections O u d)
    (hH1 : Subsingleton (actualNativeAffineModuleCohomology p (P O u d) 1))
    (U V : X.Opens) (hUV : U ⊔ V = ⊤) (z : Γ(X, U ⊓ V)) :
    let W := actualZariskiLinePowerSections_nonvanishing O u s
    let D := W ⊓ (U ⊓ V)
    ∃ a : Γ(X, W ⊓ U), ∃ b : Γ(X, W ⊓ V),
      res (inf_le_inf_left W (inf_le_right : U ⊓ V ≤ V)) b -
        res (inf_le_inf_left W (inf_le_left : U ⊓ V ≤ U)) a =
        res (inf_le_right : D ≤ U ⊓ V) z := by
  let := structureHasExt X
  let C : Bool → X.Opens | false => U | true => V
  have hC : iSup C = ⊤ := by simpa only [iSup_bool_eq, C, sup_comm] using hUV
  let F := (affineGroundModuleSheafFunctor p).obj (P O u d)
  let r := M O u d (le_top : U ⊓ V ≤ ⊤) s
  obtain ⟨a,b,hab⟩ := exists_twoOpenCech_difference_of_nativeH1_zero
    ((forgetCoefficients (J := Opens.grothendieckTopology X)).obj F) hH1 C hC (z • r)
  change Γ(P O u d, U) at a
  change Γ(P O u d, V) at b
  change M O u d (inf_le_right : U ⊓ V ≤ V) b -
    M O u d (inf_le_left : U ⊓ V ≤ U) a = z • r at hab
  let W := actualZariskiLinePowerSections_nonvanishing O u s
  let D := W ⊓ (U ⊓ V)
  let l : D ≤ W ⊓ U := inf_le_inf_left _ inf_le_left
  let k : D ≤ W ⊓ V := inf_le_inf_left _ inf_le_right
  obtain ⟨a',ha⟩ := (actualZariskiLinePowerSection_scalar_bijective O u hO hu s
    (inf_le_left : W ⊓ U ≤ W)).2 (M O u d inf_le_right a)
  obtain ⟨b',hb⟩ := (actualZariskiLinePowerSection_scalar_bijective O u hO hu s
    (inf_le_left : W ⊓ V ≤ W)).2 (M O u d inf_le_right b)
  refine ⟨a',b',?_⟩
  apply (actualZariskiLinePowerSection_scalar_bijective O u hO hu s (inf_le_left : D ≤ W)).1
  have h := congrArg (M O u d (inf_le_right : D ≤ U ⊓ V)) hab
  have h₁ := congrArg (M O u d l) ha
  have h₂ := congrArg (M O u d k) hb
  simp only [M, r, map_sub, map_smulₛₗ, ← openModuleRestriction_trans] at h h₁ h₂
  dsimp only [M, res]
  rw [sub_smul, h₁, h₂]
  exact h

end WP.AlgebraicGeometry.MarkedCurves
