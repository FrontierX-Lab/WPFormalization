import Papers.WP.Proof.Geometry.ActualCycleHorocycleProjection

noncomputable section
open Set unitInterval Topology

namespace WP.Geometry.PeriodicIntervalChains

/-- The explicit cyclic endpoint relation IS an equivalence: this is proved from the
full exact fibers, not obtained by silently enlarging the relation with EqvGen. -/
def cyclicEndpointSetoid (m : ℕ) : Setoid (Fin m × I) where
  r := cyclicEndpointRel m
  iseqv := by
    have hr : StrictAnti (fun k : ℕ => -(k : ℝ)) := by
      intro k l hkl
      exact neg_lt_neg (by exact_mod_cast hkl)
    have hrel (a b : Fin m × I) :
        chainCircleMap (fun k => -(k : ℝ)) m (m : ℝ) a =
          chainCircleMap (fun k => -(k : ℝ)) m (m : ℝ) b ↔ cyclicEndpointRel m a b := by
      have hm : 0 < m := (Nat.zero_le a.1.val).trans_lt a.1.isLt
      exact chainCircleMap_eq_iff _ hr m (m : ℝ) (m : ℝ) (by exact_mod_cast hm)
        (Or.inl rfl) (by simp) a b
    exact ⟨fun _ => Or.inl rfl, fun hab => (hrel _ _).mp ((hrel _ _).mpr hab).symm,
      fun hab hbc => (hrel _ _).mp (((hrel _ _).mpr hab).trans ((hrel _ _).mpr hbc))⟩

/-- Actual compactness and Hausdorffness make the true finite-chain map a closed
quotient map. Continuity and surjectivity alone are not used as a homeomorphism claim. -/
theorem chainCircleMap_isQuotientMap (r : ℕ → ℝ) (hr : StrictAnti r) (m : ℕ)
    (hm : 0 < m) (q s : ℝ) (hs : 0 < s) (hqs : q = s ∨ q = -s)
    (hp : r m = r 0 - s) : IsQuotientMap (chainCircleMap r m q) :=
  (continuous_chainCircleMap r m q).isClosedMap.isQuotientMap
    (continuous_chainCircleMap r m q) (chainCircleMap_surjective r hr m hm q s hs hqs hp)

/-- The induced map is on the quotient of the explicit endpoints of the original real
arc domain, not on a replacement polygon or arbitrary circle carrier. -/
def chainCircleQuotientMap (r : ℕ → ℝ) (hr : StrictAnti r) (m : ℕ)
    (q s : ℝ) (hs : 0 < s) (hqs : q = s ∨ q = -s) (hp : r m = r 0 - s) :
    Quotient (cyclicEndpointSetoid m) → AddCircle q :=
  Quotient.lift (chainCircleMap r m q) fun _ _ hab =>
    (chainCircleMap_eq_iff r hr m q s hs hqs hp _ _).mpr hab

@[simp] theorem chainCircleQuotientMap_mk (r : ℕ → ℝ) (hr : StrictAnti r) (m : ℕ)
    (q s : ℝ) (hs : 0 < s) (hqs : q = s ∨ q = -s) (hp : r m = r 0 - s)
    (a : Fin m × I) :
    chainCircleQuotientMap r hr m q s hs hqs hp (Quotient.mk _ a) = chainCircleMap r m q a := rfl

theorem continuous_chainCircleQuotientMap (r : ℕ → ℝ) (hr : StrictAnti r) (m : ℕ)
    (q s : ℝ) (hs : 0 < s) (hqs : q = s ∨ q = -s) (hp : r m = r 0 - s) :
    Continuous (chainCircleQuotientMap r hr m q s hs hqs hp) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr (continuous_chainCircleMap r m q)

theorem chainCircleQuotientMap_bijective (r : ℕ → ℝ) (hr : StrictAnti r) (m : ℕ)
    (hm : 0 < m) (q s : ℝ) (hs : 0 < s) (hqs : q = s ∨ q = -s)
    (hp : r m = r 0 - s) : Function.Bijective (chainCircleQuotientMap r hr m q s hs hqs hp) := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y hxy
    exact Quotient.sound ((chainCircleMap_eq_iff r hr m q s hs hqs hp x y).mp hxy)
  · intro y
    obtain ⟨a, ha⟩ := chainCircleMap_surjective r hr m hm q s hs hqs hp y
    exact ⟨Quotient.mk _ a, ha⟩

/-- The domain is a quotient of a compact finite union of closed intervals; the actual
AddCircle target is Hausdorff. The inverse is continuous by the genuine compact/T2 theorem. -/
def chainCircleQuotientHomeomorph (r : ℕ → ℝ) (hr : StrictAnti r) (m : ℕ)
    (hm : 0 < m) (q s : ℝ) (hs : 0 < s) (hqs : q = s ∨ q = -s)
    (hp : r m = r 0 - s) :
    Quotient (cyclicEndpointSetoid m) ≃ₜ AddCircle q :=
  (continuous_chainCircleQuotientMap r hr m q s hs hqs hp).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (chainCircleQuotientMap r hr m q s hs hqs hp)
      (chainCircleQuotientMap_bijective r hr m hm q s hs hqs hp))

@[simp] theorem chainCircleQuotientHomeomorph_mk (r : ℕ → ℝ) (hr : StrictAnti r) (m : ℕ)
    (hm : 0 < m) (q s : ℝ) (hs : 0 < s) (hqs : q = s ∨ q = -s)
    (hp : r m = r 0 - s) (a : Fin m × I) :
    chainCircleQuotientHomeomorph r hr m hm q s hs hqs hp (Quotient.mk _ a) =
      chainCircleMap r m q a := rfl

end WP.Geometry.PeriodicIntervalChains
