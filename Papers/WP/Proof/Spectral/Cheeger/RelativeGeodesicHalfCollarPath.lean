import Mathlib.Topology.Homotopy.Path

/-! A proper arc that stays in a single product half-collar, with both
endpoints on its waist, is homotopic into that waist with endpoints fixed.
This is the radial contraction used for the same-waist case in M.1. -/

namespace WP.Spectral.RelativeGeodesic

open unitInterval Set

private def collapseRadial (t r : I) : I :=
  ⟨(1 - (t : ℝ)) * (r : ℝ),
    mul_nonneg (sub_nonneg.mpr t.2.2) r.2.1, by
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right (sub_le_self 1 t.2.1) r.2.1).trans
          (show 1 * (r : ℝ) ≤ 1 by simpa only [one_mul] using r.2.2)⟩

private theorem collapseRadial_zero (r : I) : collapseRadial 0 r = r := by
  apply Subtype.ext
  simp [collapseRadial]

private theorem collapseRadial_one (r : I) : collapseRadial 1 r = 0 := by
  apply Subtype.ext
  simp [collapseRadial]

private theorem collapseRadial_waist (t : I) : collapseRadial t 0 = 0 := by
  apply Subtype.ext
  simp [collapseRadial]

private theorem continuous_collapseRadial :
    Continuous (fun p : I × I => collapseRadial p.1 p.2) := by
  apply continuous_induced_rng.mpr
  exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_subtype_val.comp continuous_snd)

/-- Radial homotopy from a path in the product to its waist projection.
Its endpoints agree throughout the homotopy. -/
theorem halfCollar_path_homotopic_into_waist {S : Type*} [TopologicalSpace S]
    {x y : S × I} (γ : Path x y) (hx : x.2 = 0) (hy : y.2 = 0) :
    ∃ β : Path x y, (∀ s, (β s).2 = 0) ∧ Nonempty (γ.Homotopy β) := by
  let β : Path x y :=
    { toFun := fun s => ((γ s).1, 0)
      continuous_toFun := γ.continuous.fst.prodMk continuous_const
      source' := by
        rw [γ.source]
        exact Prod.ext rfl hx.symm
      target' := by
        rw [γ.target]
        exact Prod.ext rfl hy.symm }
  refine ⟨β, fun _ => rfl, ⟨{
    toFun := fun p => ((γ p.2).1, collapseRadial p.1 (γ p.2).2)
    continuous_toFun := (γ.continuous.fst.comp continuous_snd).prodMk
      (continuous_collapseRadial.comp
        (continuous_fst.prodMk (γ.continuous.snd.comp continuous_snd)))
    map_zero_left := fun s => Prod.ext rfl (collapseRadial_zero (γ s).2)
    map_one_left := fun s => Prod.ext rfl (collapseRadial_one (γ s).2)
    prop' := ?_ }⟩⟩
  intro t s hs
  simp only [mem_insert_iff, mem_singleton_iff] at hs
  change ((γ s).1, collapseRadial t (γ s).2) = γ s
  refine Prod.ext rfl ?_
  change collapseRadial t (γ s).2 = (γ s).2
  rcases hs with rfl | rfl
  · rw [γ.source, hx, collapseRadial_waist]
  · rw [γ.target, hy, collapseRadial_waist]

/-- The radial homotopy survives projection by the actual collar chart. -/
theorem halfCollar_mapped_path_homotopic_into_waist
    {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    (ι : C(S × I, X)) {x y : S × I} (γ : Path x y) (hx : x.2 = 0) (hy : y.2 = 0) :
    ∃ β : Path (ι x) (ι y), (∀ t, β t ∈ ι '' {p | p.2 = 0}) ∧
      Nonempty ((γ.map ι.continuous).Homotopy β) := by
  obtain ⟨β, hβ, ⟨H⟩⟩ := halfCollar_path_homotopic_into_waist γ hx hy
  exact ⟨β.map ι.continuous, fun t => ⟨β t, hβ t, rfl⟩, ⟨H.map ι⟩⟩

/-- A path that cannot be homotoped into its own waist must leave the
embedded product half-collar, even when its two endpoints are on the
same boundary circle. -/
theorem essential_path_exits_same_halfCollar
    {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    (U : Set X) (e : S × I ≃ₜ U) {x y : X} (hx : x ∈ U) (hy : y ∈ U)
    (h₀ : (e.symm ⟨x, hx⟩).2 = 0) (h₁ : (e.symm ⟨y, hy⟩).2 = 0)
    (γ : Path x y)
    (hEssential : ∀ β : Path x y,
      (∀ t, β t ∈ (fun p : S × I => (e p).val) '' {p | p.2 = 0}) →
      ¬ Nonempty (γ.Homotopy β)) :
    ∃ t : I, γ t ∉ U := by
  by_contra! hStay
  let γU : Path (⟨x, hx⟩ : U) ⟨y, hy⟩ :=
    { toFun := fun t => ⟨γ t, hStay t⟩
      continuous_toFun := γ.continuous.subtype_mk hStay
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  let u₀ : S × I := e.symm ⟨x, hx⟩
  let u₁ : S × I := e.symm ⟨y, hy⟩
  let ι : C(S × I, X) := ⟨fun p => (e p).val, continuous_subtype_val.comp e.continuous⟩
  let γI : Path u₀ u₁ := γU.map e.symm.continuous
  obtain ⟨β, hβ, ⟨H⟩⟩ := halfCollar_mapped_path_homotopic_into_waist ι γI h₀ h₁
  have he₀ : ι u₀ = x := congrArg Subtype.val (e.apply_symm_apply _)
  have he₁ : ι u₁ = y := congrArg Subtype.val (e.apply_symm_apply _)
  have hγ : (γI.map ι.continuous).cast he₀.symm he₁.symm = γ := by
    ext t
    exact congrArg Subtype.val (e.apply_symm_apply (γU t))
  have hcast := H.pathCast he₀.symm he₁.symm
  rw [hγ] at hcast
  exact hEssential (β.cast he₀.symm he₁.symm) hβ ⟨hcast⟩

end WP.Spectral.RelativeGeodesic
