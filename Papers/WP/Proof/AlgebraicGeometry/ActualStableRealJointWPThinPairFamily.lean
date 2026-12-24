import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinPairOrigin

/-! Transport a family of pairwise distinct short primitive axes on mixed surfaces. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicGaps.Normal OrderTrace WP.Geometry.HyperbolicGaps.Normal.BasedPair
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.GenuineChildCut
open WP.V5.Local.WPSource WP.V5.Local.WeilPetersson WP.V5.Local.BorderedSource
open WP.V5.Local.BorderedWP Physical.Holonomy.Goldman.Periods.Filling
open ShortExit

namespace Mixed

open Leading.Fixed.Trinion.Walk
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicThin Axial Axial.Classification
variable {n : ℕ} {R₀ : CofiniteSurfaceGroup} {P : PeripheralSystem R₀.val n}
  {L : Fin n → ℝ} (ρ : BorderedWP.MarkedRepresentation P L)
local notation "D₀" => Deck (Subtype.val R₀)
local notation "Y" => BorderedWP.markedImage ρ
local notation "M" => deckEquiv ρ
local notation "Γ" => linearGroup (Y)


open Axial.PrimitiveRoots FreeLoops

theorem short_meet (a b t : D₀)
    (ha : ∀ c : D₀, ∀ k : ℕ, 2 ≤ k → c ^ k ≠ a)
    (hb : ∀ c : D₀, ∀ k : ℕ, 2 ≤ k → c ^ k ≠ b)
    (ht : 2 < |Matrix.trace (lift ρ b).val.val|)
    (x y : ℍ) (hx : dist x ((lift ρ a).val • x) < 1 / 2)
    (hy : dist y ((lift ρ b).val • y) < 1 / 2)
    (he : (lift ρ t).val • x = y) : pslConjugateOrInverse a b := by
  have hp (d : Γ) (k : ℕ) (hk : 2 ≤ k) : d ^ k ≠ lift ρ b := by
    obtain ⟨c,rfl⟩ := (lift ρ).surjective d
    exact fun hw => hb c k hk ((lift ρ).injective ((map_pow _ _ _).trans hw))
  have hs : dist y ((lift ρ (t * a * t⁻¹)).val • y) < 1 / 2 := by
    rw [← he,map_mul,map_mul,map_inv]
    simpa only [Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_smul_smul,
      (isometry_smul ℍ (lift ρ t).val).dist_eq] using hx
  have hh := deck_commute_of_small_displacement (Γ) (lift ρ b)
    (lift ρ (t * a * t⁻¹)) y hy hs
  obtain ⟨k,hk⟩ := (commute_iff_zpow_of_primitive_root (Γ) _ _ ht hp
    1 (by norm_num) (by simp) _).mp hh.symm
  have hu : t * a * t⁻¹ = b ^ k := (lift ρ).injective (by rw [map_zpow,hk])
  have hp' (c : D₀) (m : ℕ) (hm : 2 ≤ m) : c ^ m ≠ t * a * t⁻¹ := by
    intro h'
    apply ha ((MulAut.conj t).symm c) m hm
    rw [← map_pow,h']
    exact (MulAut.conj t).symm_apply_apply a
  rcases eq_or_inv_of_primitive_zpow b _ hp' k hu with h|h
  · exact ⟨t,Or.inl h.symm⟩
  have hu' := congrArg Inv.inv h
  simp only [mul_inv_rev,inv_inv,mul_assoc] at hu'
  exact ⟨t,Or.inr (by simpa only [mul_assoc] using hu'.symm)⟩

theorem short_family {k : ℕ} (d : Fin k → D₀) (hd : ∀ i, IsAxial (d i : PSL2))
    (hp : ∀ i, ∀ c : D₀, ∀ m : ℕ, 2 ≤ m → c ^ m ≠ d i)
    (ht : ∀ i, 2 < |Matrix.trace (lift ρ (d i)).val.val|)
    (hu : ∀ i, physicalLength (ρ.val.hom (d i)) < 1 / 2)
    (hn : ∀ i j, i ≠ j → ¬ pslConjugateOrInverse (d i) (d j)) :
    ∃ A : Fin k → PSLAxis (R₀).val, IsSimpleCut (R₀).val A ∧ ∀ i, (A i).deck = d i := by
  let c := fun i => lift ρ (d i)
  have hP (i) : translationLength (c i).val < 1 / 2 := by
    unfold physicalLength at hu
    unfold translationLength c
    simpa only [physicalLength,lift_smul] using hu i
  have hm (i) (b : Γ) (m : ℕ) (hk : 2 ≤ m) : b ^ m ≠ c i := by
    obtain ⟨a,rfl⟩ := (lift ρ).surjective b
    exact fun hw => hp i a m hk ((lift ρ).injective ((map_pow _ _ _).trans hw))
  let A : Fin k → PSLAxis (Y) := fun i => {
    deck := (M) (d i)
    axis := hyperbolicAxis (c i).val (ht i)
    isometry := isometry_hyperbolicAxis _ _
    period := translationLength (c i).val
    period_pos := translationLength_pos _ (ht i)
    translates := fun s => (lift_smul ρ (d i) _).symm.trans
      (hyperbolicAxis_translates _ (ht i) s)
    primitive := by
      intro a m hk
      obtain ⟨b,rfl⟩ := (M).surjective a
      exact fun hw => hp i b m hk ((M).injective ((map_pow _ _ _).trans hw)) }
  have hdist (i : Fin k) (t : ℝ) :
      dist ((A i).axis t) ((c i).val • (A i).axis t) < 1/2 := by
    have hv : (c i).val • (A i).axis t = (A i).axis (t + (A i).period) :=
      hyperbolicAxis_translates _ (ht i) t
    rw [hv,(A i).isometry.dist_eq,Real.dist_eq,show t-(t+(A i).period) = -(A i).period by ring,
      abs_neg,abs_of_pos (A i).period_pos]
    exact hP i
  have hs : IsSimpleCut (Y) A := by
    constructor
    · intro i s h₁ t h₂ he
      apply short_axis_injOn (Γ) (c i) (A i).axis (A i).isometry (A i).period
        (A i).period_pos (hP i) (hyperbolicAxis_translates _ (ht i)) (hm i) h₁ h₂
      obtain ⟨a,ha⟩ := (Representation.projection_eq_iff (Y) ((A i).axis s) ((A i).axis t)).mp he
      obtain ⟨b,rfl⟩ := (M).surjective a
      exact (OrbitSurface.projection_eq_iff (Γ) _ _).mpr ⟨lift ρ b,(lift_smul ρ b _).trans ha⟩
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨_,⟨s,rfl⟩,rfl⟩ ⟨_,⟨t,rfl⟩,he⟩
    obtain ⟨a,ha⟩ := (Representation.projection_eq_iff (Y) _ _).mp he.symm
    obtain ⟨b,rfl⟩ := (M).surjective a
    exact hn i j hij (short_meet ρ _ _ b (hp i) (hp j) (ht j) _ _
      (hdist i s) (hdist j t) ((lift_smul ρ b _).trans ha))
  obtain ⟨F,_,hF⟩ := ρ.property.marking
  have he (a : Deck (Y)) (z : ℍ) :
      F.symm ((a : PSL2) • z) = ((M).symm a : PSL2) • F.symm z := by
    apply F.injective
    rw [F.apply_symm_apply,hF,F.apply_symm_apply]
    exact congrArg (fun e : Deck (Y) => (e : PSL2) • z) ((M).apply_symm_apply a).symm
  have hy (i) : (M).symm (A i).deck = d i := (M).symm_apply_apply (d i)
  have ha (i) : IsAxial ((M).symm (A i).deck : PSL2) := by
    rw [hy]
    exact hd i
  obtain ⟨B,hB,hB'⟩ := exists_geometrically_transported_simple_axes (Y) (R₀).val
    A hs (M).symm F.symm he ha
  exact ⟨B,hB',fun i => (hB i).trans (hy i)⟩

end Mixed

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
