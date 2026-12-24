import Papers.WP.Proof.Geometry.KleinBisectorRigidity
import Papers.WP.Proof.Local.T0.PSLFreeActionOrdinaryTorsion
import Mathlib.Topology.Algebra.Module.Cardinality
import Papers.WP.Proof.Local.Representation.PSLAction

/-! On the original projective quotient, arbitrarily large radii avoid
pairs of antipodal orbit sites and triple boundary contacts. -/

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet

private theorem affine_two_zeros_transverse (f : ℂ →ᴬ[ℝ] ℝ) (c x y : ℂ)
    (hxy : x ≠ y) (hfx : f x = 0) (hfy : f y = 0) (hfc : f c ≠ 0) :
    x - c ≠ 0 ∧ ((y - c) / (x - c)).im ≠ 0 := by
  have hxc : x - c ≠ 0 := sub_ne_zero.mpr fun h => hfc (h ▸ hfx)
  refine ⟨hxc, ?_⟩
  intro hz
  let u := (y - c) / (x - c)
  have hu : (u.re : ℂ) = u := Complex.ext (by simp) (by simpa only [Complex.ofReal_im] using hz.symm)
  have hcoord : y - c = u.re • (x - c) := by
    rw [Complex.real_smul, hu]
    exact (div_mul_cancel₀ _ hxc).symm
  have hv := congrArg f.contLinear hcoord
  have hLinear (w : ℂ) : f.contLinear (w - c) = f w - f c := f.contLinear_map_vsub w c
  rw [map_smul, hLinear y, hLinear x, hfx, hfy] at hv
  have hs : u.re = 1 := by
    change 0 - f c = u.re * (0 - f c) at hv
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u.re - 1) * f c = 0 by linarith)).resolve_right hfc
  rw [hs, one_smul] at hcoord
  exact hxy (sub_left_inj.mp hcoord).symm

/-- Three distinct original hyperbolic sites admit at most one common
circumcenter. Both exact Klein bisectors are used at the same points. -/
theorem native_hyperbolic_circumcenter_unique (a b c : ℍ) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : {x : ℍ | dist x a = dist x b ∧ dist x a = dist x c}.Subsingleton := by
  intro x hx y hy
  by_contra hxy
  let f := kleinComparisonAffine a b
  let g := kleinComparisonAffine a c
  have hxF : f (klein x) = 0 := (dist_eq_iff_kleinDistanceForm_zero a b x).mp hx.1
  have hyF : f (klein y) = 0 := (dist_eq_iff_kleinDistanceForm_zero a b y).mp hy.1
  have hxG : g (klein x) = 0 := (dist_eq_iff_kleinDistanceForm_zero a c x).mp hx.2
  have hyG : g (klein y) = 0 := (dist_eq_iff_kleinDistanceForm_zero a c y).mp hy.2
  have haF : f (klein a) ≠ 0 := fun he => hab (dist_eq_zero.mp
    (((dist_eq_iff_kleinDistanceForm_zero a b a).mpr he).symm.trans (dist_self a)))
  have haG : g (klein a) ≠ 0 := fun he => hac (dist_eq_zero.mp
    (((dist_eq_iff_kleinDistanceForm_zero a c a).mpr he).symm.trans (dist_self a)))
  have hK : klein x ≠ klein y := fun he => hxy (kleinHomeomorph.injective (Subtype.ext he))
  obtain ⟨hn, ht⟩ := affine_two_zeros_transverse f (klein a) (klein x) (klein y) hK hxF hyF haF
  obtain ⟨t, ht0, he⟩ := affine_zero_pair_proportional f g (klein a) (klein x) (klein y)
    hn ht hxF hyF hxG hyG haF haG
  exact hbc (kleinDistanceForm_site_rigidity a b c t ht0 hab.symm he)

/-- The same original deck admits arbitrarily large ball radii with no
antipodal pair of orbit sites and no point incident to three distinct spheres. -/
theorem exists_nativeDirichlet_radius_without_degenerate_contacts
    (Γ : Subgroup PSL2) [DiscreteTopology Γ] (hTF : TorsionFree Γ) (lower : ℝ) :
    ∃ r : ℝ, lower < r ∧
      (∀ a b : Γ, a ≠ b → dist (a • UpperHalfPlane.I) (b • UpperHalfPlane.I) ≠ 2 * r) ∧
      (∀ a b c : Γ, a ≠ b → a ≠ c → b ≠ c → ∀ x : ℍ,
        ¬ (dist x (a • UpperHalfPlane.I) = r ∧ dist x (b • UpperHalfPlane.I) = r ∧
          dist x (c • UpperHalfPlane.I) = r)) := by
  let : Countable Γ := countable_of_Lindelof_of_discrete
  let : IsCancelSMul Γ ℍ := WP.V5.RootedHolonomy.isCancelSMul_of_discrete_no_finite_order Γ (by
    intro a ha
    obtain ⟨n, hn, he⟩ := ha.exists_pow_eq_one
    exact hTF a n hn he)
  let o := UpperHalfPlane.I
  let A := range (fun ab : Γ × Γ => dist (ab.1 • o) (ab.2 • o) / 2)
  let I := {abc : Γ × Γ × Γ // abc.1 ≠ abc.2.1 ∧ abc.1 ≠ abc.2.2 ∧ abc.2.1 ≠ abc.2.2}
  let C (i : I) : Set ℍ := {x | dist x (i.val.1 • o) = dist x (i.val.2.1 • o) ∧
    dist x (i.val.1 • o) = dist x (i.val.2.2 • o)}
  let D (i : I) := (fun x => dist x (i.val.1 • o)) '' C i
  have hD (i : I) : (D i).Countable := by
    have hSite : Function.Injective (fun a : Γ => a • o) := fun a b h => IsCancelSMul.right_cancel a b o h
    exact (native_hyperbolic_circumcenter_unique _ _ _ (hSite.ne i.property.1)
      (hSite.ne i.property.2.1) (hSite.ne i.property.2.2)).countable.image _
  have hBad : (A ∪ ⋃ i : I, D i).Countable := (countable_range _).union (countable_iUnion hD)
  obtain ⟨r, hr, hGood⟩ := (hBad.dense_compl ℝ).inter_open_nonempty (Ioi lower)
    isOpen_Ioi nonempty_Ioi
  refine ⟨r, hr, ?_, ?_⟩
  · intro a b _ h
    apply hGood
    exact Or.inl ⟨(a, b), by change dist (a • o) (b • o) / 2 = r; rw [h]; ring⟩
  · intro a b c hab hac hbc x h
    apply hGood
    apply Or.inr
    let i : I := ⟨(a, b, c), hab, hac, hbc⟩
    exact mem_iUnion.mpr ⟨i, x, ⟨h.1.trans h.2.1.symm, h.1.trans h.2.2.symm⟩, h.1⟩

#print axioms exists_nativeDirichlet_radius_without_degenerate_contacts

end WP.V5.Stage1.CoherentLift
