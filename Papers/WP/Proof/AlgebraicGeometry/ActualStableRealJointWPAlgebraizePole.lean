import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeClosed

/-! A pole witness supported on a closed point of an affine Dedekind curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre

local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ} {hr : 2 < 2 * g + n}
    {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]

local notation "X" => C.prestable.curve
local notation "q" => C.prestable.projection
local notation "M" => Surface hr C
local notation "ev" => actualMarkedOpenEvaluation

theorem pole_witness {A : Type} [CommRing A] [IsDedekindDomain A]
    {a b : A} (hb : b ≠ 0) (h : ¬ b ∣ a) :
    ∃ (p : Ideal A), p.IsMaximal ∧ ∃ f ∉ p, ∃ t ∈ p, b * f = a * t := by
  let I : Ideal A :=
    { carrier := {z | b ∣ a * z}
      add_mem' := fun {x y} hx hy => by
        change b ∣ a * (x + y)
        rw [mul_add]
        exact dvd_add hx hy
      zero_mem' := by simp
      smul_mem' := fun r z hz => by
        change b ∣ a * (r * z)
        rw [mul_left_comm]
        exact dvd_mul_of_dvd_right hz _ }
  have hp : I ≠ ⊤ := by
    intro hi
    have hx : b ∣ a * 1 := show (1 : A) ∈ I by rw [hi]; trivial
    exact h (by simpa using hx)
  obtain ⟨p,hm,hi⟩ := Ideal.exists_le_maximal I hp
  have hn : p ≠ ⊥ := p.ne_bot_iff.mpr ⟨b,hi (show b ∣ a * b from dvd_mul_left b a),hb⟩
  let B := Localization.AtPrime p
  let _ : IsDiscreteValuationRing B :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hn B
  let j := algebraMap A B
  have hd (c d : A) (hcd : j c ∣ j d) : ∃ f ∉ p, ∃ t, d * f = c * t := by
    obtain ⟨u,hu⟩ := hcd
    obtain ⟨⟨t,f⟩,hf⟩ := IsLocalization.surj p.primeCompl u
    refine ⟨f,f.property,t,IsLocalization.injective B p.primeCompl_le_nonZeroDivisors ?_⟩
    change j _ = j _
    rw [map_mul,map_mul,hu,mul_assoc]
    exact congrArg (j c * ·) hf
  rcases ValuationRing.dvd_total (j b) (j a) with he|he
  · obtain ⟨f,hf,t,ht⟩ := hd b a he
    exact (hf (hi (show b ∣ a * f from ⟨t,ht⟩))).elim
  obtain ⟨f,hf,t,ht⟩ := hd a b he
  exact ⟨p,hm,f,hf,t,hi (show b ∣ a * t from ⟨f,ht.symm⟩),ht⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison
