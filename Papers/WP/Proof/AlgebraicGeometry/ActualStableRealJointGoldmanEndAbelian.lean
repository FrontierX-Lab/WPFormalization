import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanEndReindex

/-! Transport of the actual boundary relation under conjugation, relabelling and inversion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Topology Filter
open scoped UpperHalfPlane MatrixGroups unitInterval
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.MarkedReference
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.Topology.FreePuncturedWinding
local notation "SL₂" => SL(2, ℝ)

variable {ι κ G H : Type} [Fintype ι] [Fintype κ] [Group G] [Group H]

def SignedEnds (u : ι → G) : Prop :=
  ∃ s : ι → ℤ, (∀ i, IsUnit (s i)) ∧
    (∏ i, (Abelianization.of (u i)) ^ s i) = 1

theorem map_conjugate_ends {A : Type} [CommGroup A] (f : G →* A)
    {u v : G} (h : IsConj u v) : f u = f v := by
  obtain ⟨d,hd⟩ := isConj_iff.mp h
  rw [← hd,map_mul,map_mul,map_inv]
  simp [mul_comm,mul_assoc]

theorem map_end_product {A : Type} [CommGroup A] {u : ι → G} {s : ι → ℤ}
    (h : (∏ i, (Abelianization.of (u i)) ^ s i) = 1) (f : G →* A) :
    (∏ i, f (u i) ^ s i) = 1 := by
  simpa only [map_prod,map_zpow,Abelianization.lift_apply_of,map_one] using
    congrArg (Abelianization.lift f) h

theorem signed_along {u : ι → G} {v : κ → H}
    (h : SignedEnds u) (e : ι ≃ κ) (f : G →* H)
    (he : ∀ i, IsConj (f (u i)) (v (e i)) ∨ IsConj (f (u i)) (v (e i))⁻¹) :
    SignedEnds v := by
  have ha (i : ι) : ∃ t : ℤ, IsUnit t ∧
      Abelianization.of (f (u i)) = (Abelianization.of (v (e i))) ^ t := by
    rcases he i with h|h
    · exact ⟨1,isUnit_one,by rw [zpow_one,map_conjugate_ends Abelianization.of h]⟩
    exact ⟨-1,isUnit_one.neg,by rw [zpow_neg_one,map_conjugate_ends Abelianization.of h,map_inv]⟩
  choose t ht hh using ha
  obtain ⟨s,hs,hp⟩ := h
  refine ⟨fun j => t (e.symm j) * s (e.symm j), fun _ => (ht _).mul (hs _), ?_⟩
  rw [← e.prod_comp]
  refine Eq.trans ?_ (map_end_product hp (Abelianization.of.comp f))
  apply Finset.prod_congr rfl
  intro i _
  simp only [Equiv.symm_apply_apply,MonoidHom.comp_apply,hh,zpow_mul]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods
