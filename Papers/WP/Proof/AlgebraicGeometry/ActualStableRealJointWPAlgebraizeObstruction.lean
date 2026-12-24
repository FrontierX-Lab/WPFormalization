import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeSums

/-! Comparison of regular sections with analytic functions on a smooth compact curve. -/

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


open IsManifold
variable {x : Surface hr C} {U : C.prestable.curve.Opens} {f g₁ : Surface hr C → ℂ}

variable {ι : Type}

local notation "H₁" => nativeStructureCohomology q 1

theorem obstruction [Fintype ι] (x : M) (F : ι → M → ℂ) (hF : ∀ i, Mer (F i) x) :
    ∃ v : ι → H₁, ∀ c : ι → ℂ, ∑ i, c i • v i = 0 →
      ∃ s : Γ(X, away x), Extends ((∑ i, c i • F i) - readSection s) x := by
  classical
  let _ := Deligne.Split.stable_noetherian C
  obtain ⟨W,hw,hcov,hpart⟩ := algebraic_parts x
  let A := W ⊓ away x
  let _ := actualOpenGroundAlgebra q A
  choose d hd using fun i => hpart (F i) (hF i)
  let O : Bool → (X).Opens := fun b => if b then away x else W
  have hO : iSup O = ⊤ := by rw [iSup_bool_eq]; simpa [O,sup_comm] using hcov
  obtain ⟨B,hB⟩ := exists_actualTwoOpenNativeObstruction q O hO
  refine ⟨fun i => B (d i),fun c hc => ?_⟩
  let z : Γ(X, A) := ∑ i, c i • d i
  have hz : B z = 0 := by
    dsimp [z]
    rw [map_sum]
    simpa only [map_smul] using hc
  obtain ⟨s,t,he⟩ := hB z hz
  have he' : actualPoleRestrict (show A ≤ away x from inf_le_right) t -
      actualPoleRestrict (show A ≤ W from inf_le_left) s = z := he
  have ha : Extends ((∑ i, c i • F i) - readSection z) x := by
    rw [show readSection (hr := hr) z =
        ∑ i, c i • readSection (d i) from combination c d,← Finset.sum_sub_distrib]
    exact Extends.sum _ _ fun i _ => by rw [← smul_sub]; exact (hd i).smul _
  refine ⟨t,(ha.sub (Hol.extendsAt (hol_section s hw))).congr ?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (site_mem hw)]
    with y hn hy
  have h : site y ∈ A := ⟨hy,away_iff.mpr hn⟩
  have ht := read_restrict (show A ≤ away x from inf_le_right) t h
  have hs := read_restrict (show A ≤ W from inf_le_left) s h
  have hv : readSection z y = readSection t y - readSection s y := by
    rw [← he',← ht,← hs]
    simp only [readSection,dite_eq_left (in_open.mp h),map_sub]
  simp only [Pi.sub_apply,hv]
  abel

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison
