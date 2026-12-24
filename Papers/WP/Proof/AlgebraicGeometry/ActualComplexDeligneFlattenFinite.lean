import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFiniteMasses

/-! Flattening on a closed locus finite over the lower marked quotient. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Projection

variable {P : Pieces Y d} {Q : Pieces Z e} {H : DropSystem g n}
    (F : Projection H Q P) (R : P.Pairs) {B : Q.Pairs}
    {N : ℕ} (U : P.FiniteCover N)

open Pieces.Moving.FibreIntegral.Relative

variable [∀ i, LocallyOfFiniteType (Z i).ground]
    {l : Fin (n + 1)} (m : Fin N → Hermitian.Metric (line B l))
    {i : Index Z} {j : Index Y} {x : Model d} {z : ℂ} {a : ℂ → Model e}

open LogCorrection

omit [∀ i, LocallyOfFiniteType (Z i).ground] in
theorem orbitMap_weight_mem (B : Q.Pairs) (r : Fin N) (K : Set P.Orbits) (hc : IsClosed K)
    (h : ∀ j x (hx : x ∈ (P j).coordinates.domain),
      mass R (U.normalized R r) j x ≠ 0 → P.orbit ⟨j, x, hx⟩ ∈ K)
    {y : Model e} (hy : y ∈ (Q i).coordinates.domain)
    (hs : y ∈ tsupport (F.baseWeight R U r i)) :
    F.orbitMap R B (Q.orbit ⟨i, y, hy⟩) ∈ K := by
  by_contra hn
  revert hs
  apply notMem_tsupport_iff_eventuallyEq.mpr
  have ho := (hc.preimage (F.orbitMap_continuous R B)).isOpen_compl
  filter_upwards [orbit_eventually ho hy hn] with w hw
  obtain ⟨hw, h'⟩ := hw
  exact Classical.byContradiction fun hne => h' (h _ _ (F.mapsChart i hw) hne)

theorem flatten_finite [CompactSpace P.Orbits] [CompactSpace Q.Orbits]
    (m₀ : Hermitian.Metric (line B l)) {K : Set Q.Orbits} (hk : IsClosed K)
    (hfin : ∀ v, (K ∩ F.orbitMap R B ⁻¹' {v}).Finite) :
    ∃ M : Hermitian.Metric (line B l), ∀ i y (hy : y ∈ (Q i).coordinates.domain),
      Q.orbit ⟨i, y, hy⟩ ∈ K → ∀ᶠ w in 𝓝 y, F.FibreFlat M i w := by
  have := orbit_hausdorff R
  choose m hm using fun v => flat_finite m₀ (hfin v)
  let π := F.orbitMap R B
  let O (v : P.Orbits) := (π '' (K ∩ (flatOpen (m v))ᶜ))ᶜ
  have ho : ∀ v, O v ∈ 𝓝 v := by
    intro v
    have hc := hk.inter (open_flatOpen (m v)).isClosed_compl
    apply (hc.isCompact.image (F.orbitMap_continuous R B)).isClosed.isOpen_compl.mem_nhds
    rintro ⟨u, ⟨hu, hn⟩, he⟩
    exact hn (hm v ⟨hu, he⟩)
  obtain ⟨N, U, f, W, hc, hs, ha⟩ := finite_masses_in R O ho
  refine ⟨F.fibreMean R U (m ∘ f), ?_⟩
  intro i y hy he
  apply F.fibreMean_near R U (m ∘ f) hy
  intro r hr
  apply (mem_flatOpen (m (f r)) ⟨i, y, hy⟩).mp
  by_contra hn
  have hv := F.orbitMap_weight_mem R U B r (W r) (hc r) (ha r) hy hr
  exact hs r hv ⟨_, ⟨he, hn⟩, rfl⟩

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
