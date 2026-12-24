import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedCutoffLayer

/-! A countable family whose half-level interiors cover the marked
curves has a locally finite refinement. No compactness assumption on
the entire moduli problem is needed for this step. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}

variable {Y : ι → Family g n}

namespace Pieces

variable {P : Pieces Y d}

variable {R : P.Pairs} {i j : Index Y} {x : Model d} {K : Set (Model d)}

theorem refine_countable (R : P.Pairs) {J : Type} [Countable J] (U : J → Cutoff P)
    (h : ∀ i x, x ∈ (P i).coordinates.domain → ∃ a, (U a).meets i x (1 / 2)) :
    ∃ L : Type, Nonempty (Cutoffs P L) := by
  classical
  obtain ⟨r, hr⟩ := Countable.exists_injective_nat J
  let small (a : J) := r ⁻¹' Set.Iio (r a)
  have hs (a : J) : (small a).Finite := (Set.finite_Iio _).preimage hr.injOn
  choose t ht ht' using fun a => Cutoff.layer (R := R) U (small a) (hs a) (U a)
  let L := Σ a : J, ↥(t a)
  refine ⟨L, ⟨⟨fun b => b.2.val, ?_, ?_⟩⟩⟩
  · intro i z hz
    obtain ⟨a, ha⟩ := h i z hz
    have hp : ∃ m, ∃ b, r b = m ∧ (U b).active i z :=
      ⟨r a, a, rfl, (U a).active_of_high ((U a).high_of_meets ha)⟩
    obtain ⟨b, hb, hu⟩ := Nat.find_spec hp
    have hnone : ∀ c ∈ small b, ¬(U c).active i z := by
      intro c hc hv
      have hle := Nat.find_min' hp ⟨c, rfl, hv⟩
      exact not_lt_of_ge (hb.symm ▸ hle : r b ≤ r c) hc
    obtain ⟨v, hv, hv'⟩ := ht b i z hu hnone
    exact ⟨⟨b, v, hv⟩, hv'⟩
  · intro i z hz
    obtain ⟨a, ha⟩ := h i z hz
    let B := r ⁻¹' Set.Iic (r a)
    have hB : B.Finite := (Set.finite_Iic _).preimage hr.injOn
    let T := ⋃ b ∈ B, Set.range (fun v : ↥(t b) => (⟨b, v⟩ : L))
    have hT : T.Finite := hB.biUnion (fun b _ => Set.finite_range _)
    refine ⟨hT.toFinset, ?_⟩
    filter_upwards [(U a).meets_open (R := R) (by norm_num) hz ha] with y hy
    rintro ⟨b, v⟩ hv
    apply hT.mem_toFinset.mpr
    have hle : r b ≤ r a := by
      by_contra! hh
      exact ht' b v.val v.property a hh i y hv ((U a).high_of_meets hy)
    exact Set.mem_iUnion₂.mpr ⟨b, hle, v, rfl⟩

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
