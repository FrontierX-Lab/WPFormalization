import Papers.WP.Proof.Topology.PeriodicPath.PeriodicPathContinuity

/-! A rectangle whose attaching intervals are identified by reflection
has a continuous two-sided extension with the literal twisted deck fibers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open WP.Topology.PeriodicPathLift

namespace WP.V5.Local.ConformalWitness.SubsurfaceClassificationCandidate

variable {X : Type*} [TopologicalSpace X]

private def twist (k : ℤ) (y : ℝ) : ℝ := (-1 : ℝ) ^ k * y

private theorem twist_add (k l : ℤ) (y : ℝ) : twist (k + l) y = twist k (twist l y) := by
  simp only [twist, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), mul_assoc]

private theorem twist_one (y : ℝ) : twist 1 y = -y := by simp [twist]

private theorem twist_zero (y : ℝ) : twist 0 y = y := by simp [twist]

private def extendStrip (f : C(unitInterval × ℝ, X)) (p : ℝ × ℝ) : X :=
  f (fractionParameter p.1, twist ⌊p.1⌋ p.2)

private theorem extendStrip_add_int (f : C(unitInterval × ℝ, X)) (x y : ℝ) (k : ℤ) :
    extendStrip f (x + k, y) = extendStrip f (x, twist k y) := by
  simp only [extendStrip, Int.floor_add_intCast, fractionParameter_add_int, twist_add]

private theorem extendStrip_on_unit (f : C(unitInterval × ℝ, X))
    (hseam : ∀ y, f (1, y) = f (0, -y)) (t : unitInterval) (y : ℝ) :
    extendStrip f (t.val, y) = f (t, y) := by
  by_cases he : t = 1
  · subst t
    have hArg : fractionParameter 1 = 0 := Subtype.ext (by simp [fractionParameter])
    change extendStrip f (1, y) = f (1, y)
    simpa only [extendStrip, Int.floor_one, hArg, twist_one] using (hseam y).symm
  · have hlt : t.val < 1 := lt_of_le_of_ne t.property.2 (fun h => he (Subtype.ext h))
    have ht : ⌊t.val⌋ = 0 := Int.floor_eq_iff.mpr (by simpa using And.intro t.property.1 hlt)
    have hArg : fractionParameter t.val = t := Subtype.ext
      (Int.fract_eq_self.mpr ⟨t.property.1, hlt⟩)
    simp only [extendStrip, ht, hArg, twist_zero]

private theorem extendStrip_continuous (f : C(unitInterval × ℝ, X))
    (hseam : ∀ y, f (1, y) = f (0, -y)) : Continuous (extendStrip f) := by
  let U : ℤ → Set (ℝ × ℝ) := fun n => Prod.fst ⁻¹' Icc (n : ℝ) (n + 1)
  have hf : LocallyFinite U := locallyFinite_integerCells.preimage_continuous continuous_fst
  have hcover : ⋃ n, U n = univ := by
    rw [show (⋃ n, U n) = Prod.fst ⁻¹' (⋃ n : ℤ, Icc (n : ℝ) (n + 1)) by
      simp only [U, preimage_iUnion], integerCells_cover, preimage_univ]
  refine hf.continuous hcover (fun n => isClosed_Icc.preimage continuous_fst) (fun n => ?_)
  have hC : Continuous (fun p : ℝ × ℝ =>
      f (projIcc 0 1 zero_le_one (p.1 - n), twist n p.2)) := by
    apply f.continuous.comp
    exact (continuous_projIcc.comp (continuous_fst.sub continuous_const)).prodMk
      (continuous_const.mul continuous_snd)
  apply hC.continuousOn.congr
  intro p hp
  change (n : ℝ) ≤ p.1 ∧ p.1 ≤ (n : ℝ) + 1 at hp
  let t : unitInterval := ⟨p.1 - n, ⟨by linarith [hp.1], by linarith [hp.2]⟩⟩
  have ht : t.val + n = p.1 := by dsimp [t]; ring
  have hproj : projIcc 0 1 zero_le_one (p.1 - n) = t := projIcc_val zero_le_one t
  change extendStrip f (p.1, p.2) = f (projIcc 0 1 zero_le_one (p.1 - n), twist n p.2)
  calc
    extendStrip f (p.1, p.2) = extendStrip f (t.val + n, p.2) :=
      congrArg (fun x => extendStrip f (x, p.2)) ht.symm
    _ = extendStrip f (t.val, twist n p.2) := extendStrip_add_int f _ _ _
    _ = f (t, twist n p.2) := extendStrip_on_unit f hseam _ _
    _ = _ := by rw [hproj]

/-- A closed fundamental rectangle with the prescribed reversed seam
produces a continuous open-strip parametrization with exact twisted fibers. -/
theorem exists_twisted_strip_of_fundamental_rectangle (f : C(unitInterval × ℝ, X))
    (hseam : ∀ y, f (1, y) = f (0, -y))
    (hfiber : ∀ s t : unitInterval, ∀ y z : ℝ, s < 1 → t < 1 →
      f (s, y) = f (t, z) → s = t ∧ y = z) :
    ∃ g : C(ℝ × ℝ, X), (∀ x y, g (x + 1, -y) = g (x, y)) ∧
      (∀ p q, g p = g q → ∃ k : ℤ, p.1 = q.1 + k ∧ p.2 = (-1 : ℝ) ^ k * q.2) := by
  let g : C(ℝ × ℝ, X) := ⟨extendStrip f, extendStrip_continuous f hseam⟩
  refine ⟨g, ?_, ?_⟩
  · intro x y
    change extendStrip f (x + 1, -y) = extendStrip f (x, y)
    simpa only [Int.cast_one, twist_one, neg_neg] using extendStrip_add_int f x (-y) 1
  · intro p q he
    obtain ⟨hs, ht⟩ := hfiber (fractionParameter p.1) (fractionParameter q.1)
      (twist ⌊p.1⌋ p.2) (twist ⌊q.1⌋ q.2) (fractionParameter_mem_Ico p.1).2
      (fractionParameter_mem_Ico q.1).2 he
    refine ⟨⌊p.1⌋ - ⌊q.1⌋, ?_, ?_⟩
    · have hh := congrArg Subtype.val hs
      change p.1 - (⌊p.1⌋ : ℝ) = q.1 - (⌊q.1⌋ : ℝ) at hh
      push_cast
      linarith
    · have h := congrArg (twist (-⌊p.1⌋)) ht
      rw [← twist_add, ← twist_add, neg_add_cancel, twist_zero] at h
      have hp : -⌊p.1⌋ + ⌊q.1⌋ = -(⌊p.1⌋ - ⌊q.1⌋) := by omega
      rw [hp] at h
      change p.2 = twist (⌊p.1⌋ - ⌊q.1⌋) q.2
      rw [h]
      simp only [twist, ← inv_zpow' (-1 : ℝ), inv_neg, inv_one]

end WP.V5.Local.ConformalWitness.SubsurfaceClassificationCandidate
