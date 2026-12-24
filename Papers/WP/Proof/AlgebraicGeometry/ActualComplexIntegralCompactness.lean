import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedChernConnection
import Mathlib.Analysis.Polynomial.CauchyBound

/-! Integral complex coordinates over convergent coordinates are bounded.
Cauchy's polynomial root bound therefore supplies an actual complex limit
for each coordinate along any fixed ultrafilter. -/

noncomputable section
set_option autoImplicit false
open Polynomial Filter
open scoped Topology NNReal

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

variable {R S : Type} [CommRing R] [CommRing S] {I : Type} {l : Ultrafilter I}

theorem ultralimit_of_mem {E : Type} [TopologicalSpace E] {K : Set E}
    (hK : IsCompact K) {f : I → E} (h : ∀ᶠ i in (l : Filter I), f i ∈ K) :
    ∃ z ∈ K, Tendsto f (l : Filter I) (𝓝 z) :=
  hK.ultrafilter_le_nhds' (l.map f) h

theorem integral_coordinate_limit {ρ : R →+* S} (hρ : ρ.IsIntegral)
    {w : I → S →+* ℂ} (h : ∀ r, ∃ a : ℂ, Tendsto
      (fun i => w i (ρ r)) (l : Filter I) (𝓝 a)) (s : S) :
    ∃ b : ℂ, Tendsto (fun i => w i s) (l : Filter I) (𝓝 b) := by
  obtain ⟨p, hp, hs⟩ := hρ s
  let T := Finset.range p.natDegree
  choose a ha using h
  let B := T.sup (fun n => ‖a (p.coeff n)‖₊) + 1
  have hB : ∀ᶠ i in (l : Filter I), ∀ n ∈ T, ‖w i (ρ (p.coeff n))‖₊ ≤ B := by
    apply T.eventually_all.mpr
    intro n hn
    exact (ha _).nnnorm.eventually (ge_mem_nhds
      ((Finset.le_sup (f := fun k => ‖a (p.coeff k)‖₊) hn).trans_lt
        (lt_add_of_pos_right _ zero_lt_one)))
  have hb : ∀ᶠ i in (l : Filter I), w i s ∈ Metric.closedBall (0 : ℂ) ((B : ℝ) + 1) := by
    filter_upwards [hB] with i hi
    have hr : (p.map ((w i).comp ρ)).IsRoot (w i s) := by
      rw [IsRoot.def, eval_map, ← eval₂_map, eval₂_hom, eval_map, hs, map_zero]
    have ht := hr.norm_lt_cauchyBound (hp.map _).ne_zero
    rw [cauchyBound, (hp.map _).leadingCoeff, nnnorm_one, div_one, hp.natDegree_map] at ht
    have hb' : T.sup (fun n => ‖(p.map ((w i).comp ρ)).coeff n‖₊) ≤ B := by
      apply Finset.sup_le
      intro n hn
      rw [coeff_map]
      exact hi n hn
    have hle : ‖w i s‖₊ ≤ B + 1 := ht.le.trans (add_le_add_left hb' _)
    rw [Metric.mem_closedBall, dist_zero_right]
    exact_mod_cast hle
  obtain ⟨b, _, hlim⟩ := ultralimit_of_mem (isCompact_closedBall _ _) hb
  exact ⟨b, hlim⟩

theorem integral_limit {ρ : R →+* S} (hρ : ρ.IsIntegral)
    {w : I → S →+* ℂ} (h : ∀ r, ∃ a : ℂ, Tendsto
      (fun i => w i (ρ r)) (l : Filter I) (𝓝 a)) :
    ∃ b : S →+* ℂ, ∀ s, Tendsto (fun i => w i s) (l : Filter I) (𝓝 (b s)) := by
  choose b hb using integral_coordinate_limit hρ h
  let f : S →+* ℂ :=
    { toFun := b
      map_zero' := tendsto_nhds_unique (hb 0) (by simp)
      map_one' := tendsto_nhds_unique (hb 1) (by simp)
      map_add' := fun x y => tendsto_nhds_unique (hb (x + y))
        (by simpa using (hb x).add (hb y))
      map_mul' := fun x y => tendsto_nhds_unique (hb (x * y))
        (by simpa using (hb x).mul (hb y)) }
  exact ⟨f, hb⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
