import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanEndAbelian

/-! Permuting a third marked point forces all peripheral signs to agree. -/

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

open WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial.AxisClassification WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Local.BorderedSource
local notation "π₀" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)
local notation "tr" A:max => Matrix.trace (Subtype.val (A : SL(2, ℝ)))

open WP.V5.Local.WPSource WP.V5.Local.BorderedWP
open WP.Geometry.HyperbolicMargulis

variable {R : CofiniteSurfaceGroup} {n : ℕ} (S : PeripheralSystem R.val n)

theorem weighted_end_sum {s : Fin n → ℤ}
    (h : (∏ i, Abelianization.of (S.generator i) ^ s i) = 1)
    (hS : ∀ i, PositiveParabolicPSL (S.generator i : PSL2))
    (p : Equiv.Perm (Fin n)) (χ : Deck R.val → ℝ) (hχ : ∀ a b, χ (a * b) = χ a + χ b) :
    ∑ i, s i • χ (S.generator (p i)) = 0 := by
  obtain ⟨e,he⟩ := forward_relabel S hS p
  have h₀ : χ 1 = 0 := by simpa using (hχ 1 1).symm
  let f : Deck R.val →* Multiplicative ℝ :=
    { toFun := fun a => Multiplicative.ofAdd (χ a)
      map_one' := congrArg Multiplicative.ofAdd h₀
      map_mul' := fun a b => congrArg Multiplicative.ofAdd (hχ a b) }
  have hu := map_end_product h (f.comp e.toMonoidHom)
  have hp : (∏ i, f (S.generator (p i)) ^ s i) = 1 := by
    refine Eq.trans ?_ hu
    exact Finset.prod_congr rfl fun i _ => congrArg (· ^ s i) (map_conjugate_ends f (he i))
  have hf := congrArg Multiplicative.toAdd hp
  rw [toAdd_prod] at hf
  simp only [toAdd_zpow] at hf
  exact hf

theorem equal_end_signs {s : Fin n → ℤ} (hn : 3 ≤ n)
    (h : (∏ i, Abelianization.of (S.generator i) ^ s i) = 1)
    (hS : ∀ i, PositiveParabolicPSL (S.generator i : PSL2)) (i j : Fin n) :
    s i = s j := by
  by_cases hij : i = j
  · exact congrArg _ hij
  have hcard : ({i,j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    simp [hij]
    omega
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton,not_or] at hk
  obtain ⟨χ,hχ,hi,_,hz⟩ := reference_pair_at (G := R) S i k (Ne.symm hk.1)
  have hj := hz j hij hk.2
  have he : ∑ l, (s l • χ (S.generator l) -
      s l • χ (S.generator (Equiv.swap i j l))) = 0 := by
    rw [Finset.sum_sub_distrib,weighted_end_sum S h hS (Equiv.swap i j) χ hχ,
      sub_zero]
    exact weighted_end_sum S h hS (Equiv.refl _) χ hχ
  have h₀ : (∑ l : Fin n, ((if l = i then (s i : ℝ) else 0) -
      (if l = j then (s j : ℝ) else 0))) = 0 := by
    refine Eq.trans ?_ he
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hli : l = i
    · subst l
      simp [hi,hj,hij]
    by_cases hlj : l = j
    · subst l
      simp [hi,hj,hli]
    simp [hli,hlj,Equiv.swap_apply_of_ne_of_ne hli hlj]
  rw [Finset.sum_sub_distrib] at h₀
  have ht : (s i : ℝ) = s j := by simpa [sub_eq_zero] using h₀
  exact_mod_cast ht

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods
